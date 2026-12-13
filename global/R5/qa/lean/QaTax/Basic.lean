import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Qatar 2025: wages are outside the Income Tax Law; social insurance contributions of Qatari employees

Sources (Ministry of Justice legislation API, api.moj.gov.qa, the link Global law gives for the Qatar corpus; Al
Meezan; read 2026-11-20; `qa/law/`):
* Law No. 24 of 2018 promulgating the Income Tax Law (`law-2018-24_income_tax.txt`):
  - issuing art. 2 (as amended, published 2022-12-22): the Income Tax Law does not apply to "3- الرواتب والأجور
    والبدلات وما في حكمها";
  - law art. 4 (as amended): exempt "2- الفوائد والعوائد المصرفية المستحقة للأشخاص الطبيعيين"; "4- الأرباح الرأسمالية
    ... التي يحققها أشخاص طبيعيون" (not assets of a taxable activity); "12- الدخل الإجمالي للأشخاص الطبيعيين القطريين
    المقيمين في الدولة"; art. 3(3) income from real estate in the State is State-source income.
  So a non-Qatari's rental income and business income are taxable (rate and computation not read: `unsupported`).
* Law No. 1 of 2022 promulgating the Social Insurance Law (`law-2022-1_social_insurance.txt`; Official Gazette
  No. 7 of 2022, in force six months after publication):
  - art. 1 insured: "كل قطري موظف في القطاع الحكومي أو عامل في القطاع الخاص"; art. 2-3: Qataris aged 18 or more in
    regular permanent employment;
  - art. 11: "يُحسب الاشتراك ... على أساس راتب حساب الاشتراك بما لا يزيد على (100,000) مائة ألف ريال" and
    "1- (7%) سبعة في المائة، تُستقطع من راتب حساب الاشتراك من المؤمّن عليه";
  - art. 12: the housing allowance counts up to 6,000 a month (the contract has no allowance split).
* Cabinet Decision No. 3 of 2025, executive regulations (Global law `qatar/national/acts/cabinet-decision-2025-3`,
  as in force 2025-07-01), art. 16(1): "الحد الأقصى لراتب حساب الاشتراك، (100,000) مائة ألف ريال شهرياً".

Mapping: each adult's wages are the contribution salary (basic + social allowance + housing allowance).
`"nationality"`: `national` (Qatari, default), `expatriate`, `gcc` (GCC nationals: home state's law, `unsupported`).
-/

namespace QaTax
open TaxKernel

def nationality (c : HouseholdLine) : String := (c.str? "nationality").getD "national"

/-- Law1/2022 art2 applies per Qatari insured person. The existing registered
adult nationality is ISO 3166 alpha-2; missing/empty retains the household convention.
Both rule years: original source, conditions and hashes in owners/QA/NATIONALITY_REVIEW.md. -/
def adultNationality (c : HouseholdLine) (k : Nat) (fallback : String) : String :=
  let a := ((TaxKernel.K.«adults».arr c.raw)[k]?).getD Lean.Json.null
  let iso := (a.getObjValAs? String "nationality").toOption.getD ""
  if iso == "" then fallback else if iso == "QA" then "national" else "nonQatari"

/-- Law1/2022 art. 11 (1): employee share «(7%) سبعة في المائة» (basis points). -/
def employeeRateBp : Int := 700
/-- Law1/2022 art. 3 (1): «ألا يقل عمر المؤمّن عليه عن (18) ثماني عشرة سنة». -/
def minAge : Nat := 18
/-- Law1/2022 art. 11: «بما لا يزيد على (100,000) مائة ألف ريال» a month. -/
def monthlyCeiling : Int := 100000
def ceiling : Int := monthlyCeiling * 12
def pension : Contribution := Contribution.flatCapped "socialInsurance" employeeRateBp ceiling   -- art. 11

-- provenance: property (well-formedness of the parameter record)
theorem pension_valid : TaxKernel.Contribution.wf pension = true := by decide

def personSI (a : Adult) : Int := if a.age < minAge then 0 else pension.amount a.wages

/-- Law1/2022 art13: «مبلغ (100,000) مائة ألف ريال ... الاستمرار بالاشتراك عنه على أن يُثبت الراتب»;
ER3/2025 art16(2): the salary above100000 monthly fixed at19April2022,
provided it has not fallen below the limit. Existing protectedSalary profile
supplies that historical qualification. Fixed salary, twelve covered months;
2025 and2026. Original sources/conditions: owners/QA/PROTECTED_EMPLOYEE_REVIEW.md. -/
def protectedMonthlyFrom (j : Lean.Json) : Option Int :=
  let salary := TaxKernel.K.«qaSocialProtectedMonthlySalary».int j
  if ((j.getObjValAs? String "qaSocialProfile").toOption.getD "") == "protectedSalary" && salary > monthlyCeiling then
    some salary else none

def protectedMonthly (c : HouseholdLine) : Option Int :=
  if c.year == 2025 || c.year == 2026 then protectedMonthlyFrom c.raw else none

/-- Law1/2022 art2(II)(2): «عدا أفراد أسرة صاحب العمل» in the specified
private employer class; art3(2): «علاقة العمل منتظمة بوظيفة دائمة، لا تقل مدتها عن سنة».
The existing exclusion profiles supply those complete facts, not merely kinship
or fewer paid months. Both2025/2026; owners/QA/CIVIL_EXCLUSION_REVIEW.md. -/
def excludedCivilProfile (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026) &&
    ["notRegularYear", "excludedEmployerFamily"].contains ((c.str? "qaSocialProfile").getD "")

def personSIWith (c : HouseholdLine) (a : Adult) : Int :=
  if excludedCivilProfile c then 0 else
  match protectedMonthly c with
  | none => personSI a
  | some monthly =>
    if a.age < minAge then 0 else
      -- Art11(1): «(7%) سبعة في المائة»; art13 preserves the fixed salary ceiling.
      (Contribution.flatCapped "socialInsurance" employeeRateBp (monthly * 12)).amount a.wages

def out (c : HouseholdLine) : Out :=
  let nat := nationality c
  let persons := c.adults.zipIdx
  let si := sumInts (persons.map (fun (a,k) => if adultNationality c k nat == "national" then personSIWith c a else 0))
  let nonQa := persons.any (fun (_,k) => adultNationality c k nat != "national")
  let se := persons.any (fun (a,k) => adultNationality c k nat != "national" && a.selfEmployment > 0)
  let uns :=
    (if se ∨ (nonQa ∧ c.rentalIncome > 0) then
      ["non-Qatari real-estate income is within the Income Tax Law (Law 24/2018 art. 3; art. 4(12) exempts Qataris only) and is not computed; business profit (selfEmployment) bears the 10 % of art. 9 on a line of its own on the 2026 key"] else [])
    ++ (if persons.any (fun (_,k) => adultNationality c k nat == "gcc") then
      ["GCC national: social insurance follows the home state's law (Law 4/2007), not modelled"] else [])
    ++ (if persons.any (fun (_,k) => adultNationality c k nat == "nonQatari") then
      ["Explicit non-Qatari adult nationality: Law1/2022 insured-person contributions do not apply; any home-state social-security coordination is not modelled."] else [])
  Out.make c "QA" "QAR" 0 (employeeSocial := si)
    (detail := [Out.d "socialInsurance" si, Out.dStr "nationality" nat,
      Out.dStr "note" (if excludedCivilProfile c then
        "Law1/2022arts2(II)(2),3(2): supplied qualifying employer-family exclusion or failure of regular permanent employment lasting at least one year, continuous or intermittent; no civil contribution. Profile supplies the complete exception, not merely family status or part-year wages."
        else if (protectedMonthly c).isSome then
        "Wages outside Income Tax Law24/2018 issuing art2(3); Law1/2022 arts11(1),13 and ER3/2025 art16(2):7% of qualified wages up to declared historically fixed protected salary, twelve covered months; qualification/history supplied."
        else "wages outside the Income Tax Law (Law 24/2018 issuing art. 2(3)); Law 1/2022 art. 11: 7 % up to 100,000 a month (Qataris)")])
    (unsupported := uns)

def country : Country :=
  { code := "QA", name := "Qatar (Qatari employee)", currency := "QAR", year := "2025", compute := out }

end QaTax
