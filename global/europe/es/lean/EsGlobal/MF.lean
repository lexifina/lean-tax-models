import EsGlobal.Model
import EsGlobal.CxxConcepts
import EsGlobal.Y2026.Model
import EsGlobal.HouseholdConcepts
import EsGlobal.CxeConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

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
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : Canon) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (bookedPit m args (adds.foldl add c0)) - jsonIncomeTax (bookedPit m args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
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
  let adult := (TaxKernel.K.«adults».arr household.raw).toList.getD adultIndex Json.null
  match adult.getObjVal? TaxKernel.K.«esRetaFullYearMinimum».name with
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
  let adult := (TaxKernel.K.«adults».arr household.raw).toList.getD adultIndex Json.null
  if annualLimitCents <= 0 || pension <= 0 || wages != 0 ||
      !(adult.getObjValAs? Bool "esArt213RetirementPensionConfirmed").toOption.getD false then false
  else match (adult.getObjValAs? Int "esOwnAccountAnnualGrossReceiptsCents").toOption with
    | some receipts => receipts >= pos netProfit * 100 && receipts <= annualLimitCents
    | none => false

private def retaMonthlyMinimum (numerator denominator : Int) : Int :=
  if numerator ≤ 67000 * denominator then 65359
  else if numerator ≤ 90000 * denominator then 71895
  else if numerator < 116670 * denominator then 84967
  else if numerator ≤ 130000 * denominator then 95098
  else if numerator ≤ 170000 * denominator then 96078
  else if numerator ≤ 185000 * denominator then 114379
  else if numerator ≤ 203000 * denominator then 120915
  else if numerator ≤ 233000 * denominator then 127451
  else if numerator ≤ 276000 * denominator then 135621
  else if numerator ≤ 319000 * denominator then 143791
  else if numerator ≤ 362000 * denominator then 151961
  else if numerator ≤ 405000 * denominator then 160131
  else if numerator ≤ 600000 * denominator then 173203 else 192810

private structure RetaAssessment where
  annualBase : Int
  due : Int
  regularisationConfirmed : Bool

private def retaAnnualMinimum (year : String) (household : Canon) (adultIndex : Nat) (profit : Int) : RetaAssessment :=
  let adult := (TaxKernel.K.«adults».arr household.raw).toList.getD adultIndex Json.null
  let receipts := ESTax.optionalCentsField adult "selfEmployment"
  let regular := (year == "2025" || year == "2026") && confirmedRetaMinimum household adultIndex &&
    (adult.getObjValAs? Bool "esRetaFullYearOrdinaryRegularisationConfirmed").toOption.getD false && receipts.isSome
  let rate : Int := if year == "2026" then 3150 else 3140
  let profitCents := receipts.getD (pos profit * 100)
  let monthly := if year == "2025" || year == "2026" then
      retaMonthlyMinimum (pos profitCents * 93 * 30) (100 * 365) -- RD 2064/1995 arts. 44.2, 46.2.2.ª: «se dividirá entre el número de días en situación de alta ... y se multiplicará por 30».
    else retaMonthlyMinimum (pct 9300 (pos profit) * 100 / 12) 1
  let annualCents := monthly * 12
  if year == "2025" || year == "2026" then
    ⟨divR .halfUp annualCents 100, divR .halfUp (annualCents * rate) 1000000, regular⟩
  else ⟨annualCents / 100, pct rate (annualCents / 100), false⟩ -- RD 2064/1995 art. 46.2: una estimación sin los días de alta no es una regularización.

private def unresolvedRetaCoverage (g : CanonGlobal) (adultIndex : Nat) : Bool :=
  let adult := (TaxKernel.K.«adults».arr g.household.raw).toList.getD adultIndex Json.null
  (g.year == 2025 || g.year == 2026) && EsGlobal.Cover.declaredNonresident adult &&
    !confirmedRetaMinimum g.household adultIndex -- LGSS arts. 7.1(b), 305.1, 308.1: «ejerzan su actividad en territorio nacional», «incluidas en este régimen especial».

private def retaScopeNotes (m : GlobalModel) (g : CanonGlobal) : List String :=
  if g.companyOnly then [] else
  g.household.adults.zipIdx.filterMap fun (adult, index) =>
    let raw := (TaxKernel.K.«adults».arr g.household.raw).toList.getD index Json.null
    if !unresolvedRetaCoverage g index || (raw.getObjVal? TaxKernel.K.«selfEmployment».name).isOk == false ||
        confirmedArt213RetaExemption m.year g.household index adult.pension adult.wages adult.selfEmployment then none
    else
      let conditional := if adult.selfEmployment > 0 then
        s!" Full-year ordinary minimum estimate if covered: EUR {(retaAnnualMinimum m.year g.household index adult.selfEmployment).due}; not included in totals." else ""
      some (s!"2300 LGSS arts. 7.1(b), 305.1 and 308.1, adult {index + 1}: tax nonresidence and earnings do not establish the applicable social insurance, activity periods or base. Spanish RETA is undetermined, not a zero assessment." ++ conditional)

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  let retaAdults := h.adults.zipIdx.filter fun (a, i) =>
    !unresolvedRetaCoverage g i && !confirmedArt213RetaExemption m.year h i a.pension a.wages a.selfEmployment
  (retaAdults.filterMap fun (a, i) => if 0 < a.selfEmployment || confirmedRetaMinimum h i then
    let assessment := retaAnnualMinimum m.year h i a.selfEmployment
    let title := if assessment.regularisationConfirmed then "Cuota RETA (mínimo con datos de regularización ordinaria confirmados)"
      else "Cuota RETA (estimación anual sin datos completos de regularización)"
    some (charge .sscSelf title (pos a.selfEmployment) (fun _ => assessment.annualBase) (fun _ => assessment.due)
      (event := s!"adult {i + 1}") (level := .social) (statute := "LGSS arts. 305.1 y 308; RD 2064/1995 arts. 44 y 46; Orden PJC/178/2025 y Orden PJC/297/2026 arts. 18 y 37")) else none)
  ++ (retaAdults.filterMap fun (a, i) => if 0 < a.selfEmployment then
    let assessment := retaAnnualMinimum m.year h i a.selfEmployment
    let due := assessment.due
    let title := if assessment.regularisationConfirmed then "IRPF: cuota RETA del titular con datos de regularización confirmados, gasto deducible"
      else "IRPF: cuota RETA estimada del titular, gasto deducible estimado"
    let change := stackedFrom m args g "selfEmployment" [] [(i, -(min due (pos a.selfEmployment)))]
    if change != 0 then some (flatCharge .pit title change
      (event := s!"adult {i + 1}") (statute := "LIRPF arts. 28, 30 (cotizaciones del titular a la Seguridad Social)") (base := due)) else none
    else none)

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscSelf],
     run := fun args g _ => charges m args g ++ coCharges m args g }


/-- LIRPF arts. 11.3 and 25.1(a): an expressly attributed domestic cash dividend belongs to its holder.
An unassigned record or an undifferentiated household aggregate is not evidence of sole ownership. -/
private def ownedDomesticDividends (g : CanonGlobal) : List Int := Id.run do
  let adults := (TaxKernel.K.«adults».arr g.household.raw).toList
  let records := (TaxKernel.K.«incomes».arr g.raw).toList
  if !(g.year == 2025 || g.year == 2026) || g.entity != .household || adults.length != 2 ||
      g.household.married || !g.household.children.isEmpty || records.length != g.incomes.length ||
      !(adults.all fun adult => TaxKernel.K.«taxResident».bool adult && !EsGlobal.Cover.art93Signal adult) then return []
  return [0, 1].map fun owner => isum (((g.incomes.zip records).filter fun (item, record) =>
    item.kind == .dividend && !item.foreign && item.withheld == 0 && item.amount > 0 &&
    item.person == owner && (record.getObjValAs? Nat "person").toOption == some owner &&
    (record.getObjValAs? Int "amount").toOption == some item.amount).map fun (item, _) => item.amount * 100)

/-- MF4: `incomes[]` records of the kinds no family of this model reads (dividend, interest, rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : Canon) : Canon :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  let key := "_esRoutedOwnedDividendsCents"
  let owned := if ks.contains .dividend && d > 0 then ownedDomesticDividends g else []
  let c := if owned.any (· > 0) || (c.raw.getObjVal? key).isOk then
    { c with raw := c.raw.setObjVal! key (toJson owned) } else c
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with pitCharges := fun result => m.pitCharges (bookedReturn m.year result),
           unsupported := fun args g => m.unsupported args g ++ retaScopeNotes m g,
           families := m.families ++ [family m], route := fun g => foldRecords [.dividend, .interest, .rent] g (m.route g) }

-- base: EsGlobal.dated
def before : DatedModel := EsGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end EsGlobal.MF
