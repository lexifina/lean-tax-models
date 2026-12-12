import KhGlobal.Education
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cambodia: employer life and health insurance, 2025 and 2026
Prakas575(19September2024) arts15(2)(ញ),17,18,24; Law2023 arts42,48,51.
Art15(2)(ញ): «លើកលែងតែមានផ្តល់អត្ថប្រយោជន៍បន្ថែមដូចគ្នាឱ្យដល់
និយោជិតគ្រប់គ្នាដោយគ្មានការបែងចែកតាមតួនាទី ឬមុខងារ».
Art17: «អត្រា ២០ (ម្ភៃ) ភាគរយ»; tax-inclusive market value under art18.
Each policy has its own classification and exception facts; uniform coverage is not
inferred from the number of household adults or from equal premium payments.
Source URLs, original quotations, dates, hashes and conditions: owners/KH/INSURANCE_LAW.md.
-/
namespace KhGlobal.Insurance
open TaxKernel TaxKernel.Global Lean

def policies (j : Json) : Except String (List Json) :=
  match j.getObjVal? TaxKernel.K.«employerInsuranceBenefits».name with
  | .error _ => .ok []
  | .ok .null => .ok []
  | .ok (.arr xs) => .ok xs.toList
  | .ok _ => .error "employerInsuranceBenefits requires an array of policy records"

def policyValue (j : Json) : Except String Int := do
  match j with
  | .obj _ => pure ()
  | _ => throw "insurance policy requires an object"
  if !Housing.present j "value" then throw "insurance policy value is not provided"
  Housing.whole j "value"

def active (j : Json) : Bool :=
  match policyValue j with
  | .ok n => n != 0
  | .error _ => true

def amount (g : CanonGlobal) (adult policy : Json) : Except String Int := do
  let value ← policyValue policy
  if value == 0 then return 0
  let kind ← KhTax.salaryClass policy "kind"
  if kind != "life" && kind != "health" then
    throw "insurance policy kind must identify life or health insurance"
  if ← Housing.boolean policy "statutoryContribution" then
    throw "statutory social-security contribution classification is not computed as an insurance benefit"
  let insuredPerson ← KhTax.salaryClass policy "insuredPerson"
  if insuredPerson != "" && insuredPerson != "employee" then
    throw "family or other insured-person attribution is not computed"
  let form ← KhTax.salaryClass policy "benefitForm"
  if form != "" && form != "premium" then
    throw "policy transfer, proceeds or reimbursement valuation is not computed"
  if g.entity == .company then throw "company insurance payroll requires employee-level reporting"
  if g.household.year != 2025 && g.household.year != 2026 then
    throw "insurance rule year is not read"
  if TaxKernel.K.«wages».int adult <= 0 then
    throw "insurance-only or negative cash remuneration requires salary-base reconciliation"
  let employment ← KhTax.salaryClass adult "employmentType"
  if employment != "" && employment != "ordinary" then
    throw "special employment source and exemption conditions are not computed"
  let source ← KhTax.salaryClass adult "wagesSource"
  if source != "" && source != "domestic" then
    throw "foreign or mixed employment-source allocation is not computed"
  if !(← Housing.boolean adult "taxResident" true) then
    throw "nonresident insurance source and treaty conditions are not computed"
  Housing.country adult "salarySourceCountry"
  Housing.country adult "employerCountry"
  if ← Housing.boolean adult "salaryTreatyClaimed" then
    throw "salary treaty conditions are not computed"
  if (← Housing.whole policy "inReportedWages") != 0 then
    throw "insurance included in reported wages requires salary-base reconciliation"
  let allEmployees ← Housing.boolean policy "allEmployees"
  let equalBenefits ← Housing.boolean policy "equalBenefits"
  let positionNeutral ← Housing.boolean policy "positionNeutral"
  if allEmployees && equalBenefits && positionNeutral then return 0
  let facts := [("allEmployees", allEmployees), ("equalBenefits", equalBenefits),
    ("positionNeutral", positionNeutral)]
  let someTrue := facts.any (fun (_,v) => v)
  let missing := facts.any (fun (key,_) => !Housing.present policy key)
  let knownFalse := facts.any (fun (key,v) => Housing.present policy key && !v)
  if someTrue && missing && !knownFalse then
    throw "insurance exception requires all-employee, equal-benefit and position-neutral facts"
  if ← Housing.boolean policy "reliefClaimed" then
    throw "other insurance relief conditions are not computed"
  if value % 5 != 0 then
    throw "fractional KHR insurance tax: rounding precision has not been established"
  return value / 5

def taxLabel : String := "Salary tax on employer life or health insurance"

def statute : String :=
  "Law on Taxation2023 arts42,48,51; Prakas575(19September2024) arts12,15(2)(ញ),17,18,24: " ++
  "20% of tax-inclusive employer life/health insurance benefit value received in the year; " ++
  "same benefits for all employees without position/function distinctions excluded; " ++
  "ordinary resident domestic employment, separate cash wages, independent policy records; " ++
  "fixed rule2025/2026. Original quotations/URLs/hashes: owners/KH/INSURANCE_LAW.md."

def family : Family :=
  { name := "1100 salary tax on employer insurance", covers := [.pit],
    run := fun _ g _ => (Housing.adults g).zipIdx.flatMap fun (adult,a) =>
      match policies adult with
      | .error _ => []
      | .ok ps => ps.zipIdx.flatMap fun (policy,p) =>
          if !active policy then [] else
          match amount g adult policy with
          | .error _ => []
          | .ok tax =>
              if tax == 0 then [] else
              [charge .pit taxLabel (TaxKernel.K.«value».int policy) id (fun _ => tax)
                (event := s!"adult {a+1} policy {p+1}") (statute := statute)] }

def unsupported (g : CanonGlobal) : List String :=
  (Housing.adults g).zipIdx.flatMap fun (adult,a) =>
    match policies adult with
    | .error why => [s!"employer insurance adult {a+1} not computed: " ++ why]
    | .ok ps => ps.zipIdx.flatMap fun (policy,p) =>
        if !active policy then [] else
        let messageLabel := s!"employer insurance adult {a+1} policy {p+1}"
        match amount g adult policy with
        | .error why => [messageLabel ++ " not computed: " ++ why]
        | .ok _ => [messageLabel ++ ": social-contribution classification and valuation are not computed; existing cash-wage contributions are retained"]

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family],
    unsupported := fun args g => m.unsupported args g ++ unsupported g }

def wrap (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }
end KhGlobal.Insurance
