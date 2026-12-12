import KhGlobal.HealthRisk
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cambodia: employer-provided accommodation, 2025 and 2026
Law on Taxation 2023 arts42,48,51; Prakas575(19September2024) arts12,15-18,24.
Art17: «អត្រា ២០ (ម្ភៃ) ភាគរយ» (20%); art18: market value including taxes.
Art16 excludes work accommodation «ក្នុងលក្ខណៈជារួមនិងសមស្របដោយមិនគិតអំពីឋានៈ តួនាទី».
The annual employerHousingValue is the tax-inclusive rental value of occupancy,
separate from reported cash wages, not a building's purchase value. Ordinary
resident employees of domestic employers are represented. Other benefit kinds,
foreign/treaty cases and contribution valuation are explicitly incomplete.
Official copies, Khmer quotations, both-year conditions: owners/KH/HOUSING_LAW.md.
-/
namespace KhGlobal.Housing
open TaxKernel TaxKernel.Global Lean

def present (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with
  | .error _ | .ok .null => false
  | _ => true

def whole (j : Json) (key : String) : Except String Int := do
  if !present j key then return 0
  PrivateReceipts.whole j key

def boolean (j : Json) (key : String) (dflt : Bool := false) : Except String Bool := do
  match j.getObjVal? key with
  | .error _ | .ok .null => pure dflt
  | .ok (.bool b) => pure b
  | _ => throw (key ++ " requires a boolean")

def country (j : Json) (key : String) : Except String Unit := do
  match j.getObjVal? key with
  | .error _ | .ok .null => pure ()
  | .ok (.str s) =>
    if s == "" || s == "KH" || s == "kh" then pure ()
    else throw (key ++ ": foreign employment and credit conditions are not computed")
  | _ => throw (key ++ " requires a country string")

def active (j : Json) : Bool :=
  present j "employerHousingValue" &&
    match whole j "employerHousingValue" with
    | .ok v => v != 0
    | .error _ => true

def amount (g : CanonGlobal) (j : Json) : Except String Int := do
  let value ← whole j "employerHousingValue"
  if value == 0 then return 0
  if g.entity == .company then throw "company payroll accommodation requires employee-level reporting"
  if g.household.year != 2025 && g.household.year != 2026 then throw "housing rule year is not read"
  if TaxKernel.K.«wages».int j <= 0 then
    throw "housing-only or negative cash remuneration requires family and salary-base reconciliation"
  let employment ← KhTax.salaryClass j "employmentType"
  if employment != "" && employment != "ordinary" then
    throw "special employment source and exemption conditions are not computed"
  let source ← KhTax.salaryClass j "wagesSource"
  if source != "" && source != "domestic" then
    throw "foreign or mixed employment-source allocation is not computed"
  let resident ← boolean j "taxResident" true
  if !resident then throw "nonresident accommodation source and treaty conditions are not computed"
  country j "salarySourceCountry"
  country j "employerCountry"
  if ← boolean j "salaryTreatyClaimed" then throw "salary treaty conditions are not computed"
  if (← whole j "housingInReportedWages") != 0 then
    throw "housing included in reported wages requires salary-base reconciliation"
  let work ← boolean j "housingCollectiveForWork"
  let reasonable ← boolean j "housingReasonable"
  let neutral ← boolean j "housingPositionNeutral"
  if work && reasonable && neutral then return 0
  if work || reasonable || neutral then
    if !(["housingCollectiveForWork", "housingReasonable", "housingPositionNeutral"].all (present j)) then
      throw "collective-work accommodation requires all three exception facts"
  if ← boolean j "housingReliefClaimed" then
    throw "other accommodation relief, including Circular011 policy conditions, is not computed"
  if value % 5 != 0 then throw "fractional KHR housing tax: rounding precision has not been established"
  return value / 5

def adults (g : CanonGlobal) : List Json :=
  (TaxKernel.K.«adults».arr g.household.raw).toList

def statute : String :=
  "Law on Taxation 2023 arts42,48,51; Prakas575(19September2024) arts12,15(2)(c),16-18,24: 20% of tax-inclusive market rental value of employer accommodation; collective reasonable work provision independent of position excluded; resident ordinary domestic employment, separate cash wages; fixed rule in2025/2026. Source quotations/URLs/hashes: owners/KH/HOUSING_LAW.md."

def family : Family :=
  { name := "1100 salary tax on employer accommodation", covers := [.pit],
    run := fun _ g _ => (adults g).zipIdx.flatMap fun (j,k) =>
      if !active j then [] else
      match amount g j with
      | .error _ => []
      | .ok tax =>
        if tax == 0 then [] else
        [charge .pit "Salary tax on employer-provided housing" (TaxKernel.K.«employerHousingValue».int j) id
          (fun _ => tax) (event := s!"adult {k + 1}") (statute := statute)] }

def unsupported (g : CanonGlobal) : List String :=
  (adults g).zipIdx.flatMap fun (j,k) =>
    if !active j then [] else
    match amount g j with
    | .error why => [s!"employer housing adult {k + 1} not computed: " ++ why]
    | .ok _ => [s!"employer housing adult {k + 1}: social-contribution valuation of accommodation is not computed; existing cash-wage contributions are retained"]

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family],
    unsupported := fun args g => m.unsupported args g ++ unsupported g }
def wrap (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }
end KhGlobal.Housing
