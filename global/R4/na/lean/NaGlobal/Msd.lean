import NaGlobal.Y2026.Pit
import NaGlobal.PensionAttribution
import NaGlobal.MsdPayroll
import TaxKernel.Keys
import TaxKernel.KeyRead
import NaGlobal.FamilyIds

namespace NaGlobal.Msd
open TaxKernel TaxKernel.Global

def annualBasicWage (monthlyMaximum : Int) (employee : Adult) : Int :=
  if employee.wages ≤ 0 || employee.age ≥ 65 then 0
  else min (12 * monthlyMaximum) (max (12 * 500) employee.wages)

def assessmentBase (year : Nat) (monthlyMaximum : Int) (employee : Adult) (data : Lean.Json) : Except String Rat := do
  let registration := match ← MsdPayroll.registrationDate data with
    | none => 0
    | some (registered, month) => 12 * registered + month - (12 * year + 2)
  let .ok months := data.getObjVal? TaxKernel.K.«msdAssessmentYearBasicWagesByMonth».name | do
    if registration > 1 && employee.wages > 0 && employee.age < 65 then
      throw "March through February basic wages needed for the stated registration date"
    return annualBasicWage monthlyMaximum employee
  let .arr values := months | throw "March through February basic wages must be an array"
  if values.size != 12 then throw "monthly basic wages must cover March through February"
  if let .ok calendar := data.getObjVal? TaxKernel.K.«allRegisteredEmployerBasicWagesByMonth».name then
    let .arr earlier := calendar | throw "calendar and assessment-year monthly wage records cannot be reconciled"
    if earlier.size != 12 || !MsdPayroll.sameWages (earlier.extract 2 12) (values.extract 0 10) then
      throw "calendar and assessment-year basic wages differ in the common March through December period"
  let mut record := Lean.Json.mkObj [("age", data.getObjValD TaxKernel.K.«age».name), ("basicWagesByMonth", months)]
  if let .ok pattern := data.getObjVal? TaxKernel.K.«msdWorkPattern».name then record := record.setObjVal! TaxKernel.K.«msdWorkPattern».name pattern
  let (_, ticks, _) ← MsdPayroll.workerInPeriod ⟨500, monthlyMaximum, 500, monthlyMaximum⟩ record (.ok registration) "March through February"
  return ticks / 12

def assessments (year : Nat) (monthlyMaximum : Int) (household : HouseholdLine) :=
  let records := TaxKernel.K.«adults».arr household.raw
  household.adults.zipIdx.map fun (adult, index) => assessmentBase year monthlyMaximum adult (records[index]?.getD Lean.Json.null)

def assessmentNotes (bases : List (Except String Rat)) : List String :=
  bases.zipIdx.filterMap fun (result, index) => match result with
    | .ok _ => none
    | .error reason => some s!"2100 MSD employee: adult {index + 1}: {reason}; employee contribution for this member not computed (GN 198/1995 regs. 5, 8 as amended by GN 53/2008 and GN 49/2009)"

def annual (year : Nat) (monthlyMaximum : Int) (household : HouseholdLine) (original : Out) : Out :=
  let bases := assessments year monthlyMaximum household
  let basic := (bases.filterMap Except.toOption).sum
  let employeeTicks := 90 * basic.num
  let divisor := (basic.den : Int) * BP
  let employee := if (household.bool? "w5Contrib").getD true then divR .halfUp employeeTicks divisor else 0
  let combined := divR .halfUp (2 * employeeTicks) divisor
  { original with employeeSocial := employee, unsupported := original.unsupported ++ assessmentNotes bases, detail := original.detail.map fun (key, value) =>
      if key == "msdEmployee" then Out.d key employee
      else if key == "msdCombinedEmployerEmployee" then Out.d key combined else (key, value) }

def memberCountry (year : Nat) (monthlyMaximum : Int) (original : Country) : Country :=
  { original with
    compute := fun household => annual year monthlyMaximum household (PensionAttribution.adjust household (original.compute household))
    computeWith := fun args household => annual year monthlyMaximum household (PensionAttribution.adjust household (original.computeWith args household)) }

def country25 := memberCountry 2025 11000 NaTax.country
def country26 := memberCountry 2026 12500 Y2026.Pit.k26

def employerCharge (twelfths : Rat) (basis event : String) (bearer : Bearer) : Charge :=
  let divisor := 12 * (twelfths.den : Int)
  let amount := divR .halfUp (90 * twelfths.num) (divisor * BP)
  charge .sscEmployer "Maternity Leave, Sick Leave and Death Benefit Fund, employer contribution"
    (divR .halfUp twelfths.num divisor) id (fun _ => amount) (event := event) (level := .social)
    (bearer := bearer) (statute := basis)

def householdBase (bands : MsdPayroll.Bands) (input : CanonGlobal) (employee : Adult) (index : Nat) : Except String (Rat × String) := do
  let data := adultJson input index
  let mut record := Lean.Json.mkObj [("age", data.getObjValD TaxKernel.K.«age».name)]
  for key in ["annualBasicWage", "msdRegistrationDate", "msdWorkPattern"] do
    if let .ok value := data.getObjVal? key then record := record.setObjVal! key value
  let seasonal := record.getObjValD TaxKernel.K.«msdWorkPattern».name == Lean.Json.str "requiredPartOfEachYear"
  let spread := "; GN 198/1995 reg. 5(5)(b): total qualifying basic wages for recurring part-year employment spread over the calendar year"
  let .ok months := data.getObjVal? TaxKernel.K.«allRegisteredEmployerBasicWagesByMonth».name | do
    if (← MsdPayroll.registrationMonth input.year data) > 0 then
      throw "monthly basic wages needed from the month of registration (GN 53/2008 para. 5)"
    if (data.getObjVal? TaxKernel.K.«basicWagesByMonth».name).isOk then throw "this household line needs wages across all registered employers, not an individual payer schedule"
    if (data.getObjVal? TaxKernel.K.«annualBasicWage».name).isOk then
      let (_, ticks, _) ← MsdPayroll.worker input.year bands record
      return (ticks, if seasonal then spread else "; equal-month estimate from the employee's stated calendar-year basic wages across registered employers")
    if let .ok pattern := data.getObjVal? TaxKernel.K.«msdWorkPattern».name then
      if pattern != Lean.Json.str "ordinary" then throw "qualifying basic wages and a classified work pattern needed for the calendar year"
    return (if employee.age ≥ 65 || employee.wages ≤ 0 then 0 else (MsdPayroll.twelfths bands employee.wages : Rat), "")
  if let .ok own := data.getObjVal? TaxKernel.K.«basicWagesByMonth».name then
    let consistent := match own, months with
      | .arr first, .arr second => MsdPayroll.sameWages first second
      | _, _ => false
    if !consistent then throw "this household line is for all registered employers together, not an individual payer schedule"
  let (_, ticks, _) ← MsdPayroll.worker input.year bands (record.setObjVal! TaxKernel.K.«basicWagesByMonth».name months)
  return (ticks, if seasonal then spread else "; GN 198/1995 regs. 5, 8(b): monthly basic wages across the employee's registered employers for this calendar year")

def householdNotes (bands : MsdPayroll.Bands) (input : CanonGlobal) : List String :=
  input.household.adults.zipIdx.filterMap fun (adult, index) =>
    match householdBase bands input adult index with
    | .ok _ => none
    | .error reason => some s!"2200 MSD employer: adult {index + 1}: {reason}; calendar employer contribution not computed (GN 198/1995 regs. 5, 8)"

def employerFamily (bands : MsdPayroll.Bands) (basis : String) (original : Family) : Family :=
  if (original.id != some NaGlobal.FamilyIds.fam2200MaternityLeaveSickLeaveAndDeathBe) then original else
  { original with
    run := fun _ input _ =>
      if input.entity == .company then
        match MsdPayroll.calculate bands input with
        | .ok (base, messages) =>
          let statute := if messages.contains MsdPayroll.sharingBasis then basis ++ "; " ++ MsdPayroll.sharingBasis else basis
          if base > 0 then [employerCharge base statute "payroll" .entity] else []
        | .error _ => []
      else
      input.household.adults.zipIdx.filterMap fun (employee, index) =>
        match householdBase bands input employee index with
        | .ok (ticks, evidence) =>
          if ticks ≤ 0 then none else some (employerCharge ticks (basis ++ evidence) s!"adult {index + 1}" .employer)
        | .error _ => none }

def employer25 := employerFamily MsdPayroll.year25
  "Social Security Act 34 of 1994 ss. 1, 21; GN 198/1995 regs. 1, 8(b); SSC MSD band through February 2025, GN 275/2024 from March 2025"

def employer26 := employerFamily MsdPayroll.year26
  "Social Security Act 34 of 1994 ss. 1, 21; GN 198/1995 regs. 1, 8(b); GN 275/2024 through February 2026, GN 236/2026 from March 2026"

def dated (models : DatedModel) : DatedModel :=
  let wrap := fun (year : Nat) (original : GlobalModel) (taxpayer : Country) (employer : Family → Family) (bands : MsdPayroll.Bands) =>
    { original with
      pit := (GlobalModel.ofCountry taxpayer).pit
      families := original.families.map employer
      unsupported := fun args input => original.unsupported args input ++ (if input.entity == .company then MsdPayroll.notes bands input else PensionAttribution.notes input.household ++ householdNotes bands input ++ assessmentNotes (assessments year bands.laterMax input.household)) }
  { base := wrap 2025 models.base country25 employer25 MsdPayroll.year25,
    years := models.years.map fun model =>
      if (toString model.year) == "2026" then
        wrap 2026 model country26 employer26 MsdPayroll.year26
      else model }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualBasicWage 11000 { age := 64, wages := 1 } == 6000
#guard annualBasicWage 11000 { age := 65, wages := 120000 } == 0
#guard (country25.compute { id := "floor", adults := [{ wages := 5999 }] }).employeeSocial == 54
#guard (country25.compute { id := "fraction", adults := [{ wages := 30000 }] }).employeeSocial == 270
#guard (country25.compute { id := "cap", adults := [{ wages := 180000 }] }).employeeSocial == 1188
#guard (country26.compute { id := "cap", adults := [{ wages := 180000 }] }).employeeSocial == 1350

end NaGlobal.Msd
