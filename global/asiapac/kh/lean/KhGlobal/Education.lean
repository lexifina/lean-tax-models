import KhGlobal.Housing
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cambodia: employer education benefits, 2025 and 2026
Prakas575(19September2024) arts15(2)(ជ/ឈ),17,18,24; Law2023 arts42,48,51.
Art17: «អត្រា ២០ (ម្ភៃ) ភាគរយ» on tax-inclusive market value (art18).
Art15(2)(ជ) excludes education within a training programme directly related to work;
art15(2)(ឈ) includes educational assistance for the employee's children.
Annual values are separate from cash salary and refer to services received in the year.
Ordinary resident domestic employment is represented; infant/nursery support, other
relief claims, foreign cases, salary overlap and contribution valuation are incomplete.
Official URLs, original quotations, hashes and condition map: owners/KH/EDUCATION_LAW.md.
-/
namespace KhGlobal.Education
open TaxKernel TaxKernel.Global Lean

def valueKey (child : Bool) : String :=
  if child then "employerChildTuitionValue" else "employerEducationValue"

def label (child : Bool) : String :=
  if child then "Salary tax on employer-provided child tuition"
  else "Salary tax on employer-provided education"

def active (j : Json) (child : Bool) : Bool :=
  Housing.present j (valueKey child) &&
    match Housing.whole j (valueKey child) with
    | .ok value => value != 0
    | .error _ => true

def amount (g : CanonGlobal) (j : Json) (child : Bool) : Except String Int := do
  let value ← Housing.whole j (valueKey child)
  if value == 0 then return 0
  if g.entity == .company then throw "company payroll education requires employee-level reporting"
  if g.household.year != 2025 && g.household.year != 2026 then throw "education rule year is not read"
  if TaxKernel.K.«wages».int j <= 0 then
    throw "education-only or negative cash remuneration requires salary-base reconciliation"
  let employment ← KhTax.salaryClass j "employmentType"
  if employment != "" && employment != "ordinary" then
    throw "special employment source and exemption conditions are not computed"
  let source ← KhTax.salaryClass j "wagesSource"
  if source != "" && source != "domestic" then
    throw "foreign or mixed employment-source allocation is not computed"
  if !(← Housing.boolean j "taxResident" true) then
    throw "nonresident education source and treaty conditions are not computed"
  Housing.country j "salarySourceCountry"
  Housing.country j "employerCountry"
  if ← Housing.boolean j "salaryTreatyClaimed" then throw "salary treaty conditions are not computed"
  let overlapKey := if child then "childTuitionInReportedWages" else "educationInReportedWages"
  if (← Housing.whole j overlapKey) != 0 then
    throw "education included in reported wages requires salary-base reconciliation"
  if child then
    if ← Housing.boolean j "childEducationNurserySupport" then
      throw "infant or nursery support requires Labour Law limits and Circular011 policy conditions"
  else
    let training ← Housing.boolean j "educationTrainingProgram"
    let related ← Housing.boolean j "educationDirectlyRelatedToWork"
    if training && related then return 0
    if (training && !Housing.present j "educationDirectlyRelatedToWork") ||
        (related && !Housing.present j "educationTrainingProgram") then
      throw "work-training exception requires both programme and direct-work relationship facts"
  if ← Housing.boolean j "educationReliefClaimed" then
    throw "other education relief conditions are not computed"
  if value % 5 != 0 then throw "fractional KHR education tax: rounding precision has not been established"
  return value / 5

def statute (child : Bool) : String :=
  "Law on Taxation 2023 arts42,48,51; Prakas575(19September2024) arts12,15(2)(" ++
  (if child then "ឈ" else "ជ") ++
  "),17,18,24: 20% of tax-inclusive market value of employer education services received in the year; " ++
  (if child then "ordinary child school/university tuition; infant/nursery support separate; "
   else "employee education outside directly work-related training programmes; ") ++
  "resident ordinary domestic employment, separate cash wages; fixed rule in2025/2026. Source quotations/URLs/hashes: owners/KH/EDUCATION_LAW.md."

def family : Family :=
  { name := "1100 salary tax on employer education", covers := [.pit],
    run := fun _ g _ => (Housing.adults g).zipIdx.flatMap fun (j,k) =>
      [false, true].flatMap fun child =>
        if !active j child then [] else
        match amount g j child with
        | .error _ => []
        | .ok tax =>
          if tax == 0 then [] else
          [charge .pit (label child) (intField j (valueKey child)) id
            (fun _ => tax) (event := s!"adult {k + 1}") (statute := statute child)] }

def unsupported (g : CanonGlobal) : List String :=
  (Housing.adults g).zipIdx.flatMap fun (j,k) =>
    [false, true].flatMap fun child =>
      if !active j child then [] else
      let messageLabel := s!"employer education adult {k + 1} ({valueKey child})"
      match amount g j child with
      | .error why => [messageLabel ++ " not computed: " ++ why]
      | .ok _ => [messageLabel ++ ": social-contribution classification and valuation are not computed; existing cash-wage contributions are retained"]

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family],
    unsupported := fun args g => m.unsupported args g ++ unsupported g }

def wrap (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }
end KhGlobal.Education
