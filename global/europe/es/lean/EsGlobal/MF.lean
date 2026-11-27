import EsGlobal.Model
import EsGlobal.CxxConcepts
import EsGlobal.Y2026.Model
import EsGlobal.HouseholdConcepts
import EsGlobal.CxeConcepts
import TaxKernel.Global2

/-!
# ES: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

* Self-employed contributions (MF2): a self-employed person in the RETA contributes on a monthly base chosen within the tramo of the table that holds the month's net income (LGSS art. 308; RDL 13/2022); the base mínima of that tramo is the compulsory minimum, taken here. Net income for the table: the activity's net income less the 7 % deduction for generic expenses (LGSS art. 308.1 c)), a twelfth a month. Tables and rates: Orden PJC/178/2025 art. 18 (2025) and Orden PJC/297/2026 (2026), same tramos and bases mínimas in both years; rates 28.30 % common contingencies, 1.30 % professional contingencies, 0.90 % cessation of activity, 0.10 % vocational training, and the intergenerational equity mechanism 0.80 % (2025) / 0.90 % (2026): 31.40 % and 31.50 %. Reductions for new self-employed persons (tarifa plana, LGSS art. 38 ter) need the start date (no input) and are not applied; the deduction of the cuota as an expense of the IRPF activity income is not applied here.
* Income tax deduction of these contributions (MF2): the cuota is a deductible expense of the activity in the IRPF (LIRPF art. 28, 30); computed with the year's own income tax on the self-employment income less the deductible amount.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace EsGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "selfEmployment" (toJson (intField a "selfEmployment" + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : Canon) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? "incomePayers" with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? "payer" with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    let ev := s!"income {n + 1}"
    ((f.run args g' []).filter (fun c => c.event == ev || c.event.startsWith (ev ++ " "))).map fun c => { c with event := event }

/-- LGSS arts. 305.1 and 308.1: habitual activity establishes coverage independently of profit.
`esRetaFullYearMinimum` declares ordinary coverage all year, the minimum base of the applicable tranche, and no special reduction. -/
private def confirmedRetaMinimum (household : Canon) (adultIndex : Nat) : Bool :=
  let adult := (arrField household.raw "adults").toList.getD adultIndex Json.null
  match adult.getObjVal? "esRetaFullYearMinimum" with
  | .ok (.bool true) => true
  | _ => false

/-- LGSS art. 213.4: the adult receives a Spanish contributory retirement pension throughout the own-account work.
Complete annual gross receipts in cents are a sufficient upper bound; net profit alone does not establish eligibility. -/
private def confirmedArt213RetaExemption (year : String) (household : Canon) (adultIndex : Nat)
    (pension wages netProfit : Int) : Bool :=
  let annualLimitCents : Int :=
    if year == "2025" then 1657600 -- RD 87/2025 art. 3.1: «cuantía anual inferior a 16 576 euros».
    else if year == "2026" then 1709400 -- RD 126/2026 art. 3.1: «cuantía anual inferior a 17 094 euros».
    else 0
  let adult := (arrField household.raw "adults").toList.getD adultIndex Json.null
  if annualLimitCents <= 0 || pension <= 0 || wages != 0 ||
      !(adult.getObjValAs? Bool "esArt213RetirementPensionConfirmed").toOption.getD false then false
  else match (adult.getObjValAs? Int "esOwnAccountAnnualGrossReceiptsCents").toOption with
    | some receipts => receipts >= pos netProfit * 100 && receipts <= annualLimitCents
    | none => false

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  let retaAdults := h.adults.zipIdx.filter fun (a, i) =>
    !confirmedArt213RetaExemption m.year h i a.pension a.wages a.selfEmployment
  (retaAdults.filterMap fun (a, i) => if 0 < a.selfEmployment || confirmedRetaMinimum h i then (let rc := pct 9300 (pos a.selfEmployment) * 100 / 12; let bm : Int := (if rc ≤ 67000 then 65359 else if rc ≤ 90000 then 71895 else if rc < 116670 then 84967 else if rc ≤ 130000 then 95098 else if rc ≤ 170000 then 96078 else if rc ≤ 185000 then 114379 else if rc ≤ 203000 then 120915 else if rc ≤ 233000 then 127451 else if rc ≤ 276000 then 135621 else if rc ≤ 319000 then 143791 else if rc ≤ 362000 then 151961 else if rc ≤ 405000 then 160131 else if rc ≤ 600000 then 173203 else 192810); let rate : Int := (if m.year == "2026" then 3150 else 3140); some (charge .sscSelf "Cuota RETA (base mínima del tramo de rendimientos)" (pos a.selfEmployment) (fun _ => bm * 12 / 100) (fun y => pct rate y) (event := s!"adult {i + 1}") (level := .social) (statute := "LGSS arts. 305.1 y 308 (rendimientos netos menos 7 %); tabla de tramos y bases mínimas, tipos 28,30 + 1,30 + 0,90 + 0,10 % y MEI 0,80 % (2025) / 0,90 % (2026): Orden PJC/178/2025 art. 18, Orden PJC/297/2026"))) else none)
  ++ (if true then (retaAdults.filterMap fun (a, i) => if 0 < a.selfEmployment then (let rc := pct 9300 (pos a.selfEmployment) * 100 / 12; let bm : Int := (if rc ≤ 67000 then 65359 else if rc ≤ 90000 then 71895 else if rc < 116670 then 84967 else if rc ≤ 130000 then 95098 else if rc ≤ 170000 then 96078 else if rc ≤ 185000 then 114379 else if rc ≤ 203000 then 120915 else if rc ≤ 233000 then 127451 else if rc ≤ 276000 then 135621 else if rc ≤ 319000 then 143791 else if rc ≤ 362000 then 151961 else if rc ≤ 405000 then 160131 else if rc ≤ 600000 then 173203 else 192810); let rate : Int := (if m.year == "2026" then 3150 else 3140); let c := pct rate (bm * 12 / 100); let d := stackedFrom m args g "selfEmployment" [] [(i, -(min c (pos a.selfEmployment)))]; if d != 0 then some (flatCharge .pit "IRPF: cuota RETA del titular, gasto deducible de la actividad" d (event := s!"adult {i + 1}") (statute := "LIRPF art. 28, 30 (cotizaciones del titular a la Seguridad Social, gasto deducible de la actividad económica)") (base := c)) else none) else none) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscSelf],
     run := fun args g _ => charges m args g ++ coCharges m args g }


/-- MF4: `incomes[]` records of the kinds no family of this model reads (dividend, interest, rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : Canon) : Canon :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! "interest" (toJson (c.interest + i))).setObjVal! "dividends"
             (toJson (c.dividends + d))).setObjVal! "rentalIncome" (toJson (c.rentalIncome + r)) }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family m], route := fun g => foldRecords [.dividend, .interest, .rent] g (m.route g) }

-- base: EsGlobal.dated
def before : DatedModel := EsGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end EsGlobal.MF
