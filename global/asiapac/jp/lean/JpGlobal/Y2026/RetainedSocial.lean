import JpGlobal.Social
import JpGlobal.Y2026.Pit.Social
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Japan2026 retained employer components. 厚生年金保険法 arts20-22,81(3)-(4),82(1);
CabinetOrder2020No246 art1; JapanPensionService FY2026 pension table R08ryougaku.pdf.
"全額18.300％ 折半額9.150％"; grade1 "88,000 ...93,000"; grade32 "650,000 635,000～".
The FY2026 table expressly says childcare contribution "令和8年4月1日～適用 ...0.36％",
"令和7年4月分～令和8年3月分までの期間は0.36%" and
"被保険者個々の厚生年金保険の標準報酬月額及び標準賞与額に拠出金率を乗じて得た額の総額".
子ども・子育て支援法69-71 supplies employer obligation and pension-standard earnings basis.
MHLW FY2026 LL080312保01: "令和８（202６）年４月１日から令和９（202７）年３月31日";
employer per1000 general8.5, agriculture/forestry/fishery/sake9.5, construction10.5.
FY2025 LL070207保01 covers Jan-Mar2026 with9/10/11 respectively.
Original language operative words, source dates/hashes and conditions: Y26C/LAW2026.jsonl.
National pension and childcare contribution; no sub-national rate in these components. -/

namespace JpGlobal.Y2026.RetainedSocial
open TaxKernel TaxKernel.Global

def employmentNumerator (f : EmployerFacts) : Int :=
  let sectors := f.sectors.getD []
  if sectors.any (["horticultural_services", "cattle_horse_breeding", "dairy", "poultry", "pig_farming", "inland_aquaculture", "general_rate_seafarers"].contains) then 1035
  else if sectors.contains "construction" then 1275
  else if sectors.any (["agriculture", "forestry", "fishery", "sake_manufacturing"].contains) then 1155
  else 1035

def companyEmployment (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.company.payroll <= 0 then [] else
  let numerator := employmentNumerator (companyEmployer g)
  [charge .sscEmployer "雇用保険料 (employer payroll, 2026 statutory business category)"
    g.company.payroll pos (fun b => divR .down (numerator * b) 120000)
    (event := "payroll") (level := .social) (bearer := .employer)
    (statute := "LabourInsuranceCollectionAct12; MHLW FY2025 LL070207保01 and FY2026 LL080312保01: Jan-Mar2026 employer9/10/11 and Apr-Dec2026 employer8.5/9.5/10.5 per1000 by statutory business category; regular insured payroll evenly paid")]

/-- Months insured as an employee (JpTax26.coverMonths) from an adult's inputs: weeklyWorkHours (default 40),
employerInsuredStaff (default 51), student (default false). -/
def coverOfJson (yr w : Int) (a : Lean.Json) : Nat :=
  JpTax26.coverMonths yr w (TaxKernel.K.«weeklyWorkHours».int a 40) (TaxKernel.K.«employerInsuredStaff».int a 51)
    (TaxKernel.K.«student».bool a)

def coverOf (g : CanonGlobal) (k : Nat) : Nat :=
  coverOfJson (g.year : Int) ((g.household.adults[k]?.map (·.wages)).getD 0) (adultJson g k)

/-- Employment insurance (雇用保険法 6条 1号, 4号): 20 hours a week or more and not a day student. -/
def koyoOf (g : CanonGlobal) (k : Nat) : Bool :=
  decide (TaxKernel.K.«weeklyWorkHours».int (adultJson g k) 40 ≥ 20) && !TaxKernel.K.«student».bool (adultJson g k)

def charges (g : CanonGlobal) : List Charge :=
  -- ENG9 (2026-11-26, audit CODE3 row 22): the company pension of an ordinary insured workforce also on the 2026 key
  if g.entity == .company then companyEmployment g ++ JpGlobal.Social.companyPension2025 g else
  let adults := g.household.adults.zipIdx.filter fun (a, k) => a.wages > 0 && coverOf g k > 0
  -- Employees Pension Insurance Act arts. 9, 14(5), supp. 4-3(1),(7):
  -- full-year age 70+ is outside ordinary coverage; explicit voluntary
  -- enrollment with employer sharing is retained.
  let pensionAdults := adults.filter fun (a,k) => a.age < 71 ||
    ((adultJson g k).getObjValAs? Bool "jpOlderVoluntaryPensionEmployerHalf").toOption.getD false
  (pensionAdults.map fun (a,k) =>
    charge .sscEmployer "厚生年金保険料 (employer, 9.15 %)" a.wages
      (fun w => JpGlobal.Social.pensionStandardAnnual2025 w * (coverOf g k : Int) / 12) (fun b => divR .down (915 * b) BP)
      (event := s!"adult {k+1}") (level := .social) (bearer := .employer)
      (statute := "EmployeesPensionInsuranceAct20-22,81(3)-(4),82(1); CabinetOrder2020No246 art1; JapanPensionService FY2026 table:32standard remuneration grades88000-650000monthly, employer9.15%; constant regular pay/no bonuses"))
  -- 子ども・子育て支援法69,70(1): the same pension-insured population and standard remuneration.
  ++ (pensionAdults.map fun (a,k) =>
    charge .sscEmployer "子ども・子育て拠出金 (0.36 %)" a.wages
      (fun w => JpGlobal.Social.pensionStandardAnnual2025 w * (coverOf g k : Int) / 12) (fun b => divR .down (36 * b) BP)
      (event := s!"adult {k+1}") (level := .social) (bearer := .employer)
      (statute := "ChildAndChildcareSupportAct69-71; JapanPensionService FY2026 table:employer-only0.36% Jan-Mar and Apr-Dec2026, pension-standard remuneration basis; constant regular pay/no bonuses"))

def unsupported (g : CanonGlobal) : List String :=
  JpGlobal.Social.companyPensionDeclaredNotes g ++
  if g.entity == .company && g.company.payroll > 0 then
    [(if JpGlobal.Social.companyPensionDeclaredRequested g then "Company2026 employment insurance assumes regular insured payroll evenly paid across twelve months and the statutory business category. Missing sector uses general-business convention; special seafarer category requires explicit general_rate_seafarers. Company health and childcare contributions remain uncomputed." else if JpGlobal.Social.companyPensionEnabled2025 g && g.company.employees > 1 then "Company2026 employment insurance assumes regular insured payroll evenly paid across twelve months and the statutory business category. Missing sector uses general-business convention; special seafarer category requires explicit general_rate_seafarers. Company pension requires jpCompanyPensionInsured: all employees ordinarily insured, under70, no EmployeesPensionFund membership or bonuses; constant regular pay throughout the year. When the pension component is computed, the model splits aggregate annual payroll as evenly as possible across employees. The pension amount is conditional on this allocation, which the jpCompanyPensionInsured flag does not separately certify. Actual worker remuneration or assessed grades are needed to determine contributions for other allocations. Partial periods, reassessment, leave exemptions and eligibility decisions require further facts. Company health and childcare contributions remain uncomputed." else "Company2026 employment insurance assumes regular insured payroll evenly paid across twelve months and the statutory business category. Missing sector uses general-business convention; special seafarer category requires explicit general_rate_seafarers. Company pension requires jpCompanyPensionInsured: all employees ordinarily insured, under70, no EmployeesPensionFund membership or bonuses; equal annual pay across twelve constant months. Partial periods, reassessment, leave exemptions and eligibility decisions require further facts. Company health and childcare contributions remain uncomputed.")]
  else if g.household.adults.any (fun a => a.wages > 0) then
    ["Pension/childcare2026 use32standard remuneration grades and constant regular monthly earnings, assuming full-year ordinary insured membership. Age70/short-time eligibility, changes in assessed remuneration, bonuses, multiple employers, pension-fund members and maternity/childcare-leave exemptions require further facts. Whole-yen annual components retain the existing rounding convention; monthly settlement is not represented."]
  else []

end JpGlobal.Y2026.RetainedSocial
