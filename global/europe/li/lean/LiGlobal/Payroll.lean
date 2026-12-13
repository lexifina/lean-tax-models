import LiGlobal.Municipal
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace LiGlobal.Payroll
open TaxKernel TaxKernel.Global Lean

def fullYearOrUnspecified (raw : Json) : Bool :=
  [Json.null, toJson (0 : Nat), toJson (365 : Nat)].contains (raw.getObjValD TaxKernel.K.«employmentDays».name)

def hasJobDates (raw : Json) : Bool :=
  ["employmentStartDate", "employmentEndDate"].any (fun key => raw.getObjValD key != .null)

def periodCeiling (year : String) (raw : Json) : Option Int := do
  if !hasJobDates raw then
    if fullYearOrUnspecified raw then return LiTax.alvCeiling else none
  let first := TaxKernel.K.«employmentStartDate».str raw
  let last := TaxKernel.K.«employmentEndDate».str raw
  guard (validDate first && validDate last && first <= last)
  let start ← dateKey? first
  let finish ← dateKey? last
  let annual ← year.toNat?
  guard (start / 10000 == annual && finish / 10000 == annual)
  let mut elapsed := 0
  let mut insured := 0
  for month in [1:13] do
    if start / 100 % 100 <= month && month <= finish / 100 % 100 then
      let length := monthDays annual month
      let lower := if month == start / 100 % 100 then start % 100 else 1
      let upper := if month == finish / 100 % 100 then finish % 100 else length
      let days := upper + 1 - lower
      elapsed := elapsed + days
      insured := insured + (if lower == 1 && upper == length then 30 else days)
  guard ([Json.null, toJson (0 : Nat), toJson elapsed].contains (raw.getObjValD TaxKernel.K.«employmentDays».name))
  return min LiTax.alvCeiling (Int.ofNat insured * 350)

def hasJobList (raw : Json) : Bool := ![Json.null, .arr #[]].contains (raw.getObjValD TaxKernel.K.«employments».name)

def statedPeriod (raw : Json) : Bool := hasJobList raw || hasJobDates raw || !fullYearOrUnspecified raw

private def payForDuration (year days : Nat) (wages : Int) : Option Int := Id.run do
  let mut boundaries := #[]
  let mut yearDays := 0
  for month in [1:13] do
    let endDay := yearDays + monthDays year month
    boundaries := boundaries.push (yearDays, endDay)
    yearDays := endDay
  if days == 0 || days > yearDays then return none
  let mut known := none
  for start in [0:yearDays - days + 1] do
    let mut normalized := Int.ofNat days
    for (first, last) in boundaries do
      if start <= first && last <= start + days then normalized := normalized + 30 - Int.ofNat (last - first)
    let insured := min wages (min LiTax.alvCeiling (normalized * 350))
    if let some previous := known then
      if previous != insured then return none
    known := some insured
  return known

structure AllocatedJob where
  wages : Int
  insured : Int

def allocatedJobs (year : String) (raw : Json) (total : Int) : Option (List AllocatedJob) := do
  guard (!hasJobDates raw && [Json.null, toJson (0 : Nat)].contains (raw.getObjValD TaxKernel.K.«employmentDays».name))
  let records ← (raw.getObjValD TaxKernel.K.«employments».name).getArr?.toOption
  guard (!records.isEmpty)
  let mut payers := #[]
  let mut jobs := #[]
  let mut reported := 0
  for record in records do
    let fields ← record.getObj?.toOption
    guard (fields.toList.all fun field => ["from", "fromCountry", "workCountry", "wages", "employmentStartDate", "employmentEndDate", "employmentDays"].contains field.1)
    let payer := TaxKernel.K.«from».str record
    guard (!payer.isEmpty && payer.trimAscii.toString == payer && !payers.contains payer)
    guard (TaxKernel.K.«fromCountry».str record == "LI" && TaxKernel.K.«workCountry».str record == "LI" && hasJobDates record)
    let wage ← (record.getObjValD TaxKernel.K.«wages».name).getNat?.toOption
    guard (wage > 0)
    let ceiling ← periodCeiling year record
    let wage := Int.ofNat wage
    jobs := jobs.push { wages := wage, insured := min wage ceiling : AllocatedJob }
    payers := payers.push payer
    reported := reported + wage
  guard (reported == total)
  return jobs.toList

def coveredPay (year : String) (raw : Json) (wages : Int) : Option Int := do
  if hasJobList raw then
    let jobs ← allocatedJobs year raw wages
    return sumInts (jobs.map fun job => job.insured)
  if let some ceiling := periodCeiling year raw then return min wages ceiling
  guard (!hasJobDates raw)
  let days ← (raw.getObjValD TaxKernel.K.«employmentDays».name).getNat?.toOption
  let annual ← year.toNat?
  payForDuration annual days wages

-- AHVG Art. 36 Abs. 1 (01.01.2026): contribution duty through the last day of the month in which age 65 is attained;
-- ALVG Art. 3 Abs. 2 Bst. a, Art. 4 Abs. 4, Art. 30 Abs. 2 (01.01.2026): exempt after retirement month; ceiling CHF 10,500/month.
def retirementMonth? (raw : Json) : Option Int :=
  if statedPeriod raw || hasJobList raw then none else
  let m := TaxKernel.K.«liRetirementMonth».int raw
  if 1 ≤ m && m ≤ 12 then some m else none

def localPeriod (raw : Json) : Bool :=
  ["foreign", "nonResident", "partYear", "_liMunicipalLimited", "_liUnresolvedJobPay"].all (fun key => [Json.null, .bool false].contains (raw.getObjValD key)) &&
  ["resident", "taxResident"].all (fun key => [Json.null, .bool true].contains (raw.getObjValD key)) &&
  ["country", "residence", "residenceCountry", "taxResidence", "sourceCountry", "workCountry"].all (fun key => [Json.null, .str "LI"].contains (raw.getObjValD key)) &&
  ["residenceStart", "residenceEnd", "residentDays", "residenceDays"].all (fun key => raw.getObjValD key == .null) &&
  [Json.null, .str "ordinary"].contains (raw.getObjValD TaxKernel.K.«municipalAssessment».name)

def employmentReason (year : String) (context : Json) (adult : Adult) (raw : Json) : Option String := Id.run do
  if hasJobList raw && adult.wages <= 0 then
    return some "reported employment details require reconciliation with annual covered wages (ALVG Art. 4, 30)"
  if adult.wages > 0 then
    let kind := TaxKernel.K.«liEmploymentInsuranceClass».str raw
    if (kind != "" && kind != "ordinary") || (raw.getObjValD TaxKernel.K.«liEmploymentInsuranceClass».name != .null && (raw.getObjValD TaxKernel.K.«liEmploymentInsuranceClass».name).getStr?.isOk == false) then
      return some "employment insurance class outside ordinary compulsory domestic employment (AHVG Art. 34-39; FZEG Art. 44-46)"
    if TaxKernel.K.«foreignWorkdays».int raw > 0 || TaxKernel.K.«wagesForWorkAbroad».int raw > 0 then
      return some "applicable insurance state for foreign work not established (AHVG Art. 34)"
    let assessed := TaxKernel.K.«socialContributionAssessmentBase».int raw
    if assessed > 0 && assessed != adult.wages then
      return some "one adjusted contribution base does not identify both AHV wages and the per-employment ALV base (AHVG Art. 38; ALVG Art. 4)"
    if adult.age == 65 && (retirementMonth? raw).isNone then
      return some "pay through the end of the retirement month and the per-employment ALV ceiling are not established (AHVG Art. 36; ALVG Art. 3-4)"
    if statedPeriod raw && (!(localPeriod context && localPeriod raw) ||
        (raw.getObjValD TaxKernel.K.«age».name).getNat?.toOption != some adult.age || adult.age < 18 || adult.age > 64 ||
        (raw.getObjValD TaxKernel.K.«wages».name).getInt?.toOption != some adult.wages ||
        ![Json.null, toJson (0 : Nat), toJson adult.wages].contains (raw.getObjValD TaxKernel.K.«socialContributionAssessmentBase».name) ||
        ["foreignWorkdays", "wagesForWorkAbroad"].any (fun key => ![Json.null, toJson (0 : Nat)].contains (raw.getObjValD key))) then
      return some "ordinary domestic covered pay of one employee and full-year resident assessment required for this employment period"
    if (coveredPay year raw adult.wages).isNone then
      return some "per-employment pay and proportional ceiling required (ALVG Art. 4, 30)"
  return none

private def person (household : HouseholdLine) (index : Nat) : Json :=
  ((TaxKernel.K.«adults».arr household.raw)[index]?).getD .null

private def reason (year : String) (household : HouseholdLine) : Option String :=
  household.adults.zipIdx.findSome? fun (adult, index) => employmentReason year household.raw adult (person household index)

private def changed (year : String) (household : HouseholdLine) : Bool :=
  household.adults.any fun adult => adult.wages > 0 && (year == "2026" || adult.age < 18 || adult.age > 64)

private def dueRp (year : String) (adult : Adult) (raw : Json) : Int :=
  if adult.wages ≤ 0 || adult.age < 18 || adult.age > 65 then 0 else
    let common := LiTax.ahv + LiTax.iv + (if year == "2026" then 200 else 0)
    match (if adult.age == 65 then retirementMonth? raw else none) with
    | some m =>
      let base := divR .halfUp (adult.wages * m) 12
      let alvBase := min base (min LiTax.alvCeiling (m * 10500))
      divR .halfUp ((base * common + alvBase * LiTax.alv) * 100) LiTax.TBP
    | none =>
      let base := adult.wages
      divR .halfUp ((base * common + (coveredPay year raw base).getD 0 * LiTax.alv) * 100) LiTax.TBP

private def partialJob (year : String) (raw : Json) : Bool :=
  statedPeriod raw && !(TaxKernel.K.«employmentStartDate».str raw == year ++ "-01-01" && TaxKernel.K.«employmentEndDate».str raw == year ++ "-12-31")

def periodSource := "; ALVG Art. 4 Abs. 4 und Art. 30 Abs. 2; AHV-IV-FAK Merkblatt 1.1: unterjährige Höchstgrenze CHF 350 je Tag, ganze Monate zu 30 Tagen"

private def cite (year : String) : String :=
  "AHVG Art. 34, 36, 38; IVG Art. 27; ALVG Art. 3, 4, 30; " ++
    (if year == "2026" then "FZEG Art. 44, 46 Bst. c (0.2 %); " else "FZG Art. 44-46; ") ++ "SteG Art. 16 Abs. 3 Bst. c"

private def employeeRp (year : String) (household : HouseholdLine) (adult : Adult) (index : Nat) : Int :=
  let raw := person household index
  if changed year household || partialJob year raw then dueRp year adult raw else LiTax.contrib adult.wages * 100

def nonPensionRp (year : String) (household : HouseholdLine) (adult : Adult) (index : Nat := 0) : Int :=
  pos ((adult.wages - LiTax.employmentExpenses) * 100 - employeeRp year household adult index) + adult.selfEmployment * 100

def assessment (household : HouseholdLine) (earnings : List Int) : Int × Int :=
  let joint := household.married && household.adults.length == 2
  let children : Int := household.childrenUnder 18
  let tariff := if joint then LiTax.tariffC else if household.adults.length == 1 && children > 0 then LiTax.tariffB else LiTax.tariffA
  let units := if joint then [earnings] else earnings.map fun amount => [amount]
  let bases := units.zipIdx.map fun (unit, index) =>
    pos (sumInts unit - (if index == 0 then children * LiTax.childDeduction * 100 else 0)) / 1000 * 10
  (sumInts bases, sumInts (bases.map (LiTax.tariffRp tariff)))

private def rated (year : String) (household : HouseholdLine) (result : Json) : Json := Id.run do
  let earnings := household.adults.zipIdx.map fun (adult, index) => nonPensionRp year household adult index + LiTax.erwerbOf 0 0 adult.pension * 100
  let (taxBase, state) := assessment household earnings
  let localAmount := divR .halfUp (divR .halfUp (state * LiTax.gemeindeZuschlagMin) BP) 100
  let social := divR .halfUp (sumInts (household.adults.zipIdx.map fun (adult, index) => employeeRp year household adult index)) 100
  let detail := ((result.getObjValD TaxKernel.K.«detail».name).setObjVal! TaxKernel.K.«taxableIncome».name (toJson taxBase)).setObjVal! TaxKernel.K.«payrollStateRappen».name (toJson state)
  let source := cite year ++ (if household.adults.zipIdx.any (fun (adult, index) => adult.wages > 0 && partialJob year (person household index)) then periodSource else "")
  let detail := (detail.setObjVal! TaxKernel.K.«payrollSource».name (.str source)).setObjVal! TaxKernel.K.«note».name (.str ("SteG Art. 16, 18-19: annual own contributions deducted before the ten-franc income floor (" ++ year ++ "); Gemeindezuschlag: default municipality convention"))
  return (((result.setObjVal! TaxKernel.K.«incomeTax».name (toJson (divR .halfUp state 100))).setObjVal! TaxKernel.K.«localIncomeTax».name (toJson localAmount)).setObjVal! TaxKernel.K.«employeeSocial».name (toJson social)).setObjVal! TaxKernel.K.«detail».name detail

private def unpriced (result : Json) (why : String) : Json :=
  let detail := (((result.getObjValD TaxKernel.K.«detail».name).setObjVal! TaxKernel.K.«taxableIncome».name .null).setObjVal! TaxKernel.K.«payrollUnpriced».name (toJson true)).setObjVal! TaxKernel.K.«payrollSource».name (.str why)
  let reasonText := "Employee contributions and dependent income taxes: " ++ why
  let result := result.setObjVal! TaxKernel.K.«unsupported».name (.arr ((TaxKernel.K.«unsupported».arr result).push (.str reasonText)))
  (((result.setObjVal! TaxKernel.K.«employeeSocial».name .null).setObjVal! TaxKernel.K.«incomeTax».name .null).setObjVal! TaxKernel.K.«localIncomeTax».name .null).setObjVal! TaxKernel.K.«detail».name detail

private def route (model : GlobalModel) (entity : CanonGlobal) : HouseholdLine :=
  let household := model.route entity
  let conflict := household.adults.zipIdx.any fun (adult, index) =>
    adult.wages > 0 && statedPeriod (person household index) &&
      (!localPeriod entity.raw || Municipal.limitedResidence entity household || entity.company.payroll > 0 ||
       entity.incomes.any (fun item => item.person == index && item.kind == .wages && item.amount != 0))
  if !conflict && household.raw.getObjValD TaxKernel.K.«_liUnresolvedJobPay».name == .null then household else
    { household with raw := household.raw.setObjVal! TaxKernel.K.«_liUnresolvedJobPay».name (.bool conflict) }

def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    route := route model
    pit := fun args household =>
      let result := model.pit args household
      match reason (toString model.year) household with
      | some why => unpriced result why
      | none => if changed (toString model.year) household || household.adults.zipIdx.any (fun (adult, index) => adult.wages > 0 && partialJob (toString model.year) (person household index)) then
          rated (toString model.year) household result else result
    pitCharges := fun result =>
      let detail := result.getObjValD TaxKernel.K.«detail».name
      (model.pitCharges result).filterMap fun item =>
        if !(item.isId legacyEmployeeSocialId || item.isId legacyIncomeTaxId || item.isId legacyLocalIncomeTaxId) || TaxKernel.K.«payrollSource».str detail == "" then some item
        else if TaxKernel.K.«payrollUnpriced».bool detail then none
        else if item.isId legacyLocalIncomeTaxId then some item
        else some { item with statute := if item.isId legacyEmployeeSocialId then TaxKernel.K.«payrollSource».str detail else "SteG Art. 16, 18-19; " ++ TaxKernel.K.«payrollSource».str detail }
    unsupported := fun args entity => model.unsupported args entity ++ (if entity.companyOnly then [] else
      match reason (toString model.year) (route model entity) with
      | some why => ["Employee contributions and dependent income taxes: " ++ why]
      | none => []) }

end LiGlobal.Payroll

-- B7 statute tests: begin (Rappen in, francs out, 2026; expected values by arithmetic from the anchored SteG amount (LiTax/Anchors.lean); not the model's output)
/- SteG Art. 16 Abs. 3 Bst. a (Fassung 01.07.2026): 12 700 Franken for each minor child, taken from the earnings of the
   assessment unit (the first unit; spouses jointly). Earnings 100 000 francs: a single parent of two children
   100 000 - 2 x 12 700 = 74 600; a single person without children 100 000; spouses on 60 000 + 40 000 with two
   children 74 600; one child aged 18 (not a minor): 100 000. -/
-- provenance: statute (SteG Art. 16 Abs. 3 Bst. a, via anchor anchor_LiTax_childDeduction)
#guard (LiGlobal.Payroll.assessment { id := "l", year := 2026, adults := [{ age := 40 }], children := [{ age := 5 }, { age := 8 }] } [10000000]).1 == 74600
#guard (LiGlobal.Payroll.assessment { id := "l", year := 2026, adults := [{ age := 40 }] } [10000000]).1 == 100000
#guard (LiGlobal.Payroll.assessment { id := "l", year := 2026, adults := [{ age := 40 }, { age := 40 }], married := true, children := [{ age := 5 }, { age := 8 }] } [6000000, 4000000]).1 == 74600
#guard (LiGlobal.Payroll.assessment { id := "l", year := 2026, adults := [{ age := 40 }], children := [{ age := 18 }] } [10000000]).1 == 100000
-- B7 statute tests: end
