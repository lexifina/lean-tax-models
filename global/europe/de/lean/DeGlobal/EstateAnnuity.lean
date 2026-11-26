import DeGlobal.AssessedEstate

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
  (arrField r "priorGifts").toList.filter (fun p => intField p "yearsBefore" 11 <= 10)

def priorValue (r : Json) : Int :=
  isum ((priorGifts r).map (fun p => pos (intField p "value")))

def plainTax (cl v : Int) : Int :=
  AssessedEstate.tax cl (toMultiple .down 100 (pos (v - 20000)))

def firstTax (r : Json) : Int :=
  plainTax (intField r "deTariffClass" 3)
    (pos (intField r "annuityCapital") + pos (intField r "otherAssets"))

def donorTax (r : Json) : Int :=
  if boolField r "donorPaysTax" false then firstTax r else 0

def newValue (r : Json) : Int :=
  pos (intField r "annuityCapital") + pos (intField r "otherAssets") + donorTax r

def capitalTax (r : Json) : Int :=
  let cl := intField r "deTariffClass" 3
  let v := newValue r
  if (priorGifts r).isEmpty then plainTax cl v else
    let pv := priorValue r
    let actual := isum ((priorGifts r).map (fun p => pos (intField p "taxAssessed")))
    let deduction := max (plainTax cl pv) actual
    min (divR .down v 2) (max (plainTax cl v) (plainTax cl (v + pv) - deduction))

def rateDenominator (r : Json) : Int :=
  if (priorGifts r).isEmpty then toMultiple .down 100 (pos (newValue r - 20000))
  else pos (intField r "annuityCapital")

def immediateTax (r : Json) : Int :=
  divR .down (capitalTax r *
    toMultiple .down 100 (pos (intField r "otherAssets" + donorTax r - 20000)))
    (rateDenominator r)

def annualTax (r : Json) : Int :=
  divR .down (capitalTax r * pos (intField r "annuityAnnual")) (rateDenominator r)

def enabled (g : CanonGlobal) : Bool :=
  g.year == 2025 && boolField g.raw "deEstateAnnuityFacts" false &&
  (intField g.raw "deEstateLawYear" 2025 == 2020 || intField g.raw "deEstateLawYear" 2025 == 2025) &&
  !g.transfers.isEmpty && g.transfers.all (fun t =>
    (t.kind == .gift && t.relation == .sibling) || (t.kind == .inheritance && t.relation == .unrelated)) &&
  (arrField g.raw "transfers").all (fun r =>
    intField r "annuityCapital" 0 > 0 && intField r "annuityAnnual" 0 > 0 &&
    (if strField r "kind" == "gift" then intField r "deTariffClass" 3 == 2
     else intField r "deTariffClass" 3 == 3 && strField r "acquisitionScope" == "beforeOtherEstateDeductions") &&
    (strField r "annuityPaymentMode" == "capital" || strField r "annuityPaymentMode" == "annual23") &&
    (!boolField r "donorPaysTax" false || ((priorGifts r).isEmpty && strField r "kind" == "gift")) &&
    (strField r "annuityPaymentMode" == "capital" ||
      (intField r "otherAssets" + donorTax r >= 20000 || priorValue r >= 20000)))

def charges (g : CanonGlobal) : List Charge :=
  (g.transfers.zipIdx.map fun (t,k) =>
    let r := (arrField g.raw "transfers").getD k Json.null
    let tax := if t.kind == .gift then "Schenkungsteuer" else "Erbschaftsteuer"
    let event := s!"{if t.kind == .gift then "gift" else "inheritance"} {k+1}"
    let citation := s!"ErbStG §§10(2),14(1),(3),16(1) Nr.5/Nr.7,19(1),(3),23(1); legal year {intField g.raw "deEstateLawYear" 2025}; assessed annuity capital and annual values; ordinary assessment before other estate deductions; exact effective rate"
    if strField r "annuityPaymentMode" == "capital" then
      [charge .estate tax (newValue r)
        (fun v => toMultiple .down 100 (pos (v + priorValue r - 20000)))
        (fun _ => capitalTax r) (event := event) (statute := citation)]
    else
      [charge .estate (tax ++ " Sofortsteuer") (pos (intField r "otherAssets") + donorTax r)
        (fun v => toMultiple .down 100 (pos (v - 20000)))
        (fun _ => immediateTax r) (event := event ++ " immediate23") (statute := citation),
       charge .estate (tax ++ " Jahressteuer") (pos (intField r "annuityAnnual"))
        (fun v => v) (fun _ => annualTax r) (event := event ++ " annual23") (statute := citation)]).flatten

end DeGlobal.EstateAnnuity
