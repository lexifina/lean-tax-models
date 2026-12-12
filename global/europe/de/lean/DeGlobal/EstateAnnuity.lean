import DeGlobal.AssessedEstate
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Optional stated annuity acquisition facts, before other estate deductions.
ErbStG §§10(2),14(1),(3),16(1) Nr.5/Nr.7,19(1),(3),23(1).
https://www.gesetze-im-internet.de/erbstg_1974/__10.html
https://www.gesetze-im-internet.de/erbstg_1974/__14.html
https://www.gesetze-im-internet.de/erbstg_1974/__16.html
https://www.gesetze-im-internet.de/erbstg_1974/__19.html
https://www.gesetze-im-internet.de/erbstg_1974/__23.html
Historical §23 and H E23 read in the official ErbStH2020. Capital values of
life annuities are assessed valuation inputs, not derived from tax answers.
Annual rates retain their exact statutory ratios; no printed rounded rate is
an input. Other estate expenses and annuity exhaustion timing are separate.
-/
namespace DeGlobal.EstateAnnuity
open TaxKernel TaxKernel.Global Lean

def priorGifts (r : Json) : List Json :=
  (TaxKernel.K.«priorGifts».arr r).toList.filter (fun p => TaxKernel.K.«yearsBefore».int p 11 <= 10)

def priorValue (r : Json) : Int :=
  isum ((priorGifts r).map (fun p => pos (TaxKernel.K.«value».int p)))

def plainTax (cl v : Int) : Int :=
  AssessedEstate.tax cl (toMultiple .down 100 (pos (v - 20000)))

def firstTax (r : Json) : Int :=
  plainTax (TaxKernel.K.«deTariffClass».int r 3)
    (pos (TaxKernel.K.«annuityCapital».int r) + pos (TaxKernel.K.«otherAssets».int r))

def donorTax (r : Json) : Int :=
  if TaxKernel.K.«donorPaysTax».bool r false then firstTax r else 0

def newValue (r : Json) : Int :=
  pos (TaxKernel.K.«annuityCapital».int r) + pos (TaxKernel.K.«otherAssets».int r) + donorTax r

def capitalTax (r : Json) : Int :=
  let cl := TaxKernel.K.«deTariffClass».int r 3
  let v := newValue r
  if (priorGifts r).isEmpty then plainTax cl v else
    let pv := priorValue r
    let actual := isum ((priorGifts r).map (fun p => pos (TaxKernel.K.«taxAssessed».int p)))
    let deduction := max (plainTax cl pv) actual
    min (divR .down v 2) (max (plainTax cl v) (plainTax cl (v + pv) - deduction))

def rateDenominator (r : Json) : Int :=
  if (priorGifts r).isEmpty then toMultiple .down 100 (pos (newValue r - 20000))
  else pos (TaxKernel.K.«annuityCapital».int r)

def immediateTax (r : Json) : Int :=
  divR .down (capitalTax r *
    toMultiple .down 100 (pos (TaxKernel.K.«otherAssets».int r + donorTax r - 20000)))
    (rateDenominator r)

def annualTax (r : Json) : Int :=
  divR .down (capitalTax r * pos (TaxKernel.K.«annuityAnnual».int r)) (rateDenominator r)

def enabled (g : CanonGlobal) : Bool :=
  g.year == 2025 && TaxKernel.K.«deEstateAnnuityFacts».bool g.raw false &&
  (TaxKernel.K.«deEstateLawYear».int g.raw 2025 == 2020 || TaxKernel.K.«deEstateLawYear».int g.raw 2025 == 2025) &&
  !g.transfers.isEmpty && g.transfers.all (fun t =>
    (t.kind == .gift && t.relation == .sibling) || (t.kind == .inheritance && t.relation == .unrelated)) &&
  (TaxKernel.K.«transfers».arr g.raw).all (fun r =>
    TaxKernel.K.«annuityCapital».int r 0 > 0 && TaxKernel.K.«annuityAnnual».int r 0 > 0 &&
    (if TaxKernel.K.«kind».str r == "gift" then TaxKernel.K.«deTariffClass».int r 3 == 2
     else TaxKernel.K.«deTariffClass».int r 3 == 3 && TaxKernel.K.«acquisitionScope».str r == "beforeOtherEstateDeductions") &&
    (TaxKernel.K.«annuityPaymentMode».str r == "capital" || TaxKernel.K.«annuityPaymentMode».str r == "annual23") &&
    (!TaxKernel.K.«donorPaysTax».bool r false || ((priorGifts r).isEmpty && TaxKernel.K.«kind».str r == "gift")) &&
    (TaxKernel.K.«annuityPaymentMode».str r == "capital" ||
      (TaxKernel.K.«otherAssets».int r + donorTax r >= 20000 || priorValue r >= 20000)))

def charges (g : CanonGlobal) : List Charge :=
  (g.transfers.zipIdx.map fun (t,k) =>
    let r := (TaxKernel.K.«transfers».arr g.raw).getD k Json.null
    let tax := if t.kind == .gift then "Schenkungsteuer" else "Erbschaftsteuer"
    let event := s!"{if t.kind == .gift then "gift" else "inheritance"} {k+1}"
    let citation := s!"ErbStG §§10(2),14(1),(3),16(1) Nr.5/Nr.7,19(1),(3),23(1); legal year {TaxKernel.K.«deEstateLawYear».int g.raw 2025}; assessed annuity capital and annual values; ordinary assessment before other estate deductions; exact effective rate"
    if TaxKernel.K.«annuityPaymentMode».str r == "capital" then
      [charge .estate tax (newValue r)
        (fun v => toMultiple .down 100 (pos (v + priorValue r - 20000)))
        (fun _ => capitalTax r) (event := event) (statute := citation)]
    else
      [charge .estate (tax ++ " Sofortsteuer") (pos (TaxKernel.K.«otherAssets».int r) + donorTax r)
        (fun v => toMultiple .down 100 (pos (v - 20000)))
        (fun _ => immediateTax r) (event := event ++ " immediate23") (statute := citation),
       charge .estate (tax ++ " Jahressteuer") (pos (TaxKernel.K.«annuityAnnual».int r))
        (fun v => v) (fun _ => annualTax r) (event := event ++ " annual23") (statute := citation)]).flatten

end DeGlobal.EstateAnnuity
