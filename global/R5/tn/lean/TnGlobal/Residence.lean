import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# TN: a non-resident adult (`resident: false` or `taxResident: false`), 2025 and 2026 keys (G-gfr2c-TN)

The model taxed a non-resident's Tunisian pay and capital income on the art. 44 barème as a resident's; `resident:
false` changed nothing. Code de l'IRPP et de l'IS (2025 edition, held `R5/tn/law/code2025fr.txt`, read 2026-11-30;
LF 2026 leaves arts. 44 and 52 unchanged per the model's own notes):
* art. 52 II ter: pay "servis aux salariés non-résidents qui travaillent en Tunisie pour une ou des périodes ne
  dépassant pas en totalité 6 mois, sont soumis à une retenue à la source libératoire au taux de 20% de leur montant
  brut" (a non-resident's stay is under 183 days);
* art. 52 I c): 20 % on capital income other than deposits in foreign currency or convertible dinars; I c bis): 10 % on
  distributed income; II 1: the withholding is final ("libératoire") for sums under b and c "servies aux non-résidents
  et non établis en Tunisie" and for c bis;
* rent from a household tenant is not withheld (the tenant is not a withholding agent): it is declared alone on the
  art. 44 barème, net of the 25 % of art. 28 II (the other income being under final withholding).

Scope (anything else is computed as before): one adult stated non-resident, no children, wages and the household's
dividends, interest (bank or no payer named) and rent (aggregates or `incomes` records of those kinds, paid from
Tunisia), no self-employment, pension, capital gains, disposals, charitable or pension contributions. The resident lines
(1100: income tax, contribution sociale de solidarité) are reversed in one line and the non-resident charges added; the
CSS on the declared rent is not re-derived (its law is not in the code; nil while the net rent is under 5,000 dinars).
-/

namespace TnGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (TaxKernel.K.«adults».arr hh).toList.getD 0 Json.null

/-- One adult, stated non-resident (`resident: false`, or `taxResident: false` as the CXX concept layer names it). -/
def nonResAdult (hh : Json) : Bool :=
  (TaxKernel.K.«adults».arr hh).size == 1 &&
    (!(TaxKernel.K.«resident».bool (adult0 hh) true) || !(TaxKernel.K.«taxResident».bool (adult0 hh) true))

def incomeRecs (g : CanonGlobal) : Array Json :=
  if (TaxKernel.K.«incomes».arr g.raw).size > 0 then TaxKernel.K.«incomes».arr g.raw else TaxKernel.K.«incomes».arr g.household.raw

def kindOf (j : Json) : String :=
  match TaxKernel.K.«kind».str j with
  | "dividends" => "dividend" | "rentalIncome" => "rent" | s => s

def foreignRec (j : Json) : Bool := TaxKernel.K.«foreign».bool j false || !(TaxKernel.K.«payerResident».bool j true)

def payerFacts (g : CanonGlobal) (k : String) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with | .ok f => f | _ => Json.null)
  | _ => Json.null

def bankOrNone (p : String) : Bool := p == "" || p == "bank"

def sumK (g : CanonGlobal) (k : String) : Int :=
  isum (((incomeRecs g).toList.filter (fun j => kindOf j == k)).map (fun j => pos (TaxKernel.K.«amount».int j)))

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h && (TaxKernel.K.«children».arr h).size == 0 &&
    TaxKernel.K.«selfEmployment».int a == 0 && TaxKernel.K.«pension».int a == 0 && g.household.capitalGains == 0 &&
    TaxKernel.K.«charitable».int h == 0 && TaxKernel.K.«pensionContributions».int h == 0 && g.disposals.isEmpty &&
    bankOrNone (TaxKernel.K.«payer».str (payerFacts g "interest")) &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j) && !foreignRec j &&
      (kindOf j != "interest" || bankOrNone (TaxKernel.K.«payer».str j)))

/-- Code IRPP/IS art. 44 I barème (LF 2025). -/
def bareme (t : Int) : Int :=
  let b (lo hi : Int) : Int := max 0 (min t hi - lo)
  divR .down (1500 * b 5000 10000 + 2500 * b 10000 20000 + 3000 * b 20000 30000 + 3300 * b 30000 40000 +
    3600 * b 40000 50000 + 3800 * b 50000 70000 + 4000 * max 0 (t - 70000)) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bareme 3000 = 0 ∧ bareme 9000 = 600 ∧ bareme 20000 = 3250

def nrc (tax : String) (bp x : Int) (statute : String) : Charge :=
  flatCharge .pit tax (divR .down (bp * x) BP) (base := x) (statute := statute)

def family : TaxKernel.Global.Family :=
  { name := "non-resident individual (Code IRPP/IS art. 52 I c, c bis, II 1, II ter)", covers := [],
    run := fun _ g prev =>
      if !inScope g then [] else
      let w := pos (TaxKernel.K.«wages».int (adult0 g.household.raw))
      let r := pos g.household.rentalIncome + sumK g "rent"
      let i := pos g.household.interest + sumK g "interest"
      let d := pos g.household.dividends + sumK g "dividend"
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      let rNet := r - divR .down (2500 * r) BP
      [flatCharge .pit "IRPP et CSS calculés pour un résident (barème art. 44), non applicables à un non-résident" (-resIT)
         (statute := "Code IRPP/IS arts. 44, 52 II ter, II 1"),
       nrc "Retenue libératoire sur les salaires d'un salarié non résident (20 % du brut)" 2000 w "Code IRPP/IS art. 52 II ter",
       nrc "Retenue libératoire sur les revenus de capitaux mobiliers d'un non-résident (20 %)" 2000 i "Code IRPP/IS art. 52 I c), II 1",
       nrc "Retenue libératoire sur les revenus distribués (10 %)" 1000 d "Code IRPP/IS art. 52 I c bis), II 1",
       flatCharge .pit "IRPP sur les revenus fonciers déclarés (barème, net de 25 %)" (bareme rNet) (base := rNet)
         (statute := "Code IRPP/IS arts. 27, 28 II, 44 I")] }

def withNR (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

-- O3C literal pins: begin
-- provenance: statute (Code IRPP/IS art. 44 I barème LF 2025, irpp txt l.2074-2082: 0-5000 0 %, 5000-10000 15 %, 10000-20000 25 %, 20000-30000 30 %, 30000-40000 33 %, 40000-50000 36 %, 50000-70000 38 %, >70000 40 %)
-- 70010: 750+2500+3000+3300+3600+7600+4 = 20754; 72012: 20750+0.40×2012=21554,8 → 21554; 50005: 750+2500+3000+3300+3600+1,9 = 13151
#guard bareme 70010 = 20754 ∧ bareme 72012 = 21554 ∧ bareme 50005 = 13151
-- provenance: statute (Code IRPP/IS art. 52 I c bis: « 10 % » on distributed income to non-residents; 10 % × 12345 = 1234,5 → 1234)
#guard (nrc "x" 1000 12345 "s").due = 1234
-- O3C literal pins: end

end TnGlobal.Residence
