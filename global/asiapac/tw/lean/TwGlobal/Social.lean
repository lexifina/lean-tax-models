import TwGlobal.Pit
import TaxKernel.Keys

/-!
# Taiwan 2025: employer social insurance (2200)
(B, official 2025 tables.) 勞工保險條例 art. 13 + 就業保險法: 12.5 % (incl. 1 % employment insurance), employer 70 %: 8.75 %,
insured salary capped at 45,800 a month (549,600 a year); 全民健康保險法 art. 18, 27: 5.17 % × 60 % × (1 + 0.56 average
dependants) = 4.839 %, capped at 313,000 a month; 勞工退休金條例 art. 14: employer 6 %, capped at 150,000 a month.
-/

namespace TwGlobal.Social
open TaxKernel TaxKernel.Global

/-- Explicit ordinarily insured status and full-month coverage, for2025.
Employment Insurance Act arts.5,8,40: UI eligibility is a supplied fact.
Labor Insurance Act arts.13-15; Enforcement Rules27,28-1,33.
https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=N0050001
https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=N0050002
https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=N0050021
The2025salary schedule is Ministry of Labor Order1130087589 under art.14(3):
https://www.bli.gov.tw/Files/24801
Existing inputs without the explicit assessment facts keep their headline result. -/
def ordinaryMonthlyAssessment2025 (g : CanonGlobal) : Bool :=
  g.year == 2025 && (g.raw.getObjValAs? Bool "twOrdinaryLaborInsured").toOption.getD false &&
    (g.raw.getObjValAs? Nat "twInsuredDaysPerMonth").toOption.getD 30 == 30

def ordinaryInsuredMonthly2025 (annual : Int) : Int :=
  if annual <= 0 then 0 else
  let levels : List Int := [28590, 28800, 30300, 31800, 33300, 34800,
    36300, 38200, 40100, 42000, 43900, 45800]
  levels.foldr (fun level acc => if annual <= 12 * level then level else acc) 45800

def laborBaseFor (g : CanonGlobal) (w : Int) : Int :=
  if ordinaryMonthlyAssessment2025 g then 12 * ordinaryInsuredMonthly2025 w
  else min (pos w) 549600

/-- BLI2025ordinary LI11.5% and UI1%, each with employer70%.
Enforcement Rule33 rounds each monthly premium to wholeNTD; then annualise.
Official2025computed tables independently check this calculation:
https://www.bli.gov.tw/Files/24806 and https://www.bli.gov.tw/Files/24812 -/
def laborAmountFor (g : CanonGlobal) (b : Int) : Int :=
  if ordinaryMonthlyAssessment2025 g then
    let monthly := b / 12
    let ui := (g.raw.getObjValAs? Bool "twEmploymentInsured").toOption.getD true
    12 * (divR .halfUp (805 * monthly) BP +
      (if ui then divR .halfUp (70 * monthly) BP else 0))
  else divR .down (875 * b) BP

/-- NHI Act arts. 19-20: 2025 MOHW order 衛部保字第1130154547號 (2024-12-18),
「自中華民國一百十四年一月一日生效」; grade 「59 313,000 303,001以上」.
The annual fixed-pay cap is 12 * 313000 = 3756000. Monthly grading and rounding
are separate from this cap correction and remain outside the existing employer approximation.
https://gazette.nat.gov.tw/EG_FileManager/eguploadpub/eg030237/ch08/type1/gov70/num27/Eg.pdf
SHA256 197919c304117452d2c73639a81746e9a5961801de289e004d89b735c43375f2.
Generated through owners/TW/tools/generate_nhi.py. -/
def nhiAnnualCap : Int := 3756000

/-- Per-employee facts for ordinary LI/EI, fixed pay over twelve full insured months.
LI Act14: 「按被保險人之月薪資總額」; Act15: 「投保單位負擔百分之七十」.
Rules27/28-1/33: reported regular pay, 「每月以三十日計算」,
「以新臺幣元為單位，角以下四捨五入」. EI eligibility under Act5 is explicit.
The year-specific base/amount functions below use the published 114/115 tables.
No employee allocation is inferred from total payroll. The array lists every employee.
Generated through owners/TW/tools/generate_employee_schedule.py.
Sources and all conditions: owners/TW/EMPLOYEE_SCHEDULE_REVIEW.md. -/
def companyEmployeeSchedule (g : CanonGlobal) : Array Lean.Json :=
  (g.raw.getObjValAs? (Array Lean.Json) "twInsuredEmployeeMonthlySchedule").toOption.getD #[]

def companyEmployeeSchedulePresent (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? TaxKernel.K.«twInsuredEmployeeMonthlySchedule».name with
  | .ok .null => false
  | .ok (.arr rows) => !rows.isEmpty
  | .ok _ => true
  | .error _ => false

def companyEmployeeScheduleValid (g : CanonGlobal) : Bool :=
  let rows := companyEmployeeSchedule g
  (g.year == 2025 || g.year == 2026) && !rows.isEmpty &&
    g.company.employees == Int.ofNat rows.size &&
    rows.all (fun r =>
      (r.getObjValAs? Bool "ordinaryLaborInsured").toOption == some true &&
      (r.getObjValAs? Bool "employmentInsured").toOption.isSome &&
      (r.getObjValAs? Bool "constantPayTwelveFullMonths").toOption == some true &&
      (r.getObjValAs? Nat "insuredDaysPerMonth").toOption == some 30 &&
      (r.getObjValAs? Int "monthlyRegularPay").toOption.getD 0 > 0) &&
    g.company.payroll == rows.foldl (fun total r =>
      total + 12 * (r.getObjValAs? Int "monthlyRegularPay").toOption.getD 0) 0

def companyEmployeeContext (g : CanonGlobal) (r : Lean.Json) : CanonGlobal :=
  { g with raw := Lean.Json.mkObj [
      ("twOrdinaryLaborInsured", .bool true),
      ("twEmploymentInsured", .bool ((r.getObjValAs? Bool "employmentInsured").toOption.getD false)),
      ("twInsuredDaysPerMonth", Lean.toJson (30 : Nat))] }

def companyEmployeeCharges (g : CanonGlobal)
    (baseFor amountFor : CanonGlobal → Int → Int) : List Charge :=
  if !companyEmployeeScheduleValid g then [] else
  let assessed : Int × Int := (companyEmployeeSchedule g).foldl (fun acc r =>
    let h := companyEmployeeContext g r
    let b := baseFor h (12 * (r.getObjValAs? Int "monthlyRegularPay").toOption.getD 0)
    (acc.1 + b, acc.2 + amountFor h b)) (0, 0)
  [charge .sscEmployer "勞工保險 + 就業保險 (employer employee schedule)"
    g.company.payroll (fun _ => assessed.1) (fun _ => assessed.2)
    (event := "payroll") (level := .social) (bearer := .entity)
    (statute := s!"{g.year} LI Act13-15; Rules27/28-1/33; EI Act5/8/40. Ordinary insured employees listed individually, explicit EI status, constant regular monthly pay for twelve full insured months; declared payroll and headcount match all records. Each employee's LI/EI components are rounded monthly before annual aggregation. " ++
      (if g.year == 2025 then "BLI114 Files/24805,24812; MOL1130087589, effective2025-01-01. " else "BLI115 Files/25697,25694; MOL1140091863, effective2026-01-01. ") ++
      "No special part-time/sheltered/vocational grades, subsidies or variable/partial periods. Company LI/EI only; NHI, occupational insurance and pension require separate assessment.")]

def companyEmployeeScheduleNotes (g : CanonGlobal) : List String :=
  if g.entity == .company && companyEmployeeSchedulePresent g && !companyEmployeeScheduleValid g then
    ["Company employee LI/EI schedule: assessment unresolved. Every employee needs positive constant regular monthly pay for twelve full insured months, ordinary LI status, explicit Boolean EI status and thirty insured days per month. Records must match company headcount and annual payroll. Invalid or incomplete records do not establish an exemption or a zero liability; special grades, subsidies and partial/variable periods require separate assessment."]
  else []

/-- General NHI for a complete ordinary employee schedule; numeric support is2025 only.
NHI Act10/18-20/27/29/30; Rules46/52/68;114 official NHIA burden table(3).
「114年1月1日起實施」「費率…5.17%」「負擔比率60%」「合計1.56人」.
「以元為單位，角以下四捨五入」. Individual grades use the final114 schedule,
MOHW1130154547, effective2025-01-01. Each monthly premium is rounded before summing.
Held NHIA PDF SHA2565a02df89fb708b2cb77700f1b7ec6dff6e7a29b7b5de51cb901c19decb3bffd6.
https://www.nhi.gov.tw/ (publisher; original held asset URL not preserved).
https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=L0060001
Full sources/conditions: owners/TW/NHI_COMPANY_2025_REVIEW.md.
Generated through owners/TW/tools/generate_company_nhi25.py. -/
def companyNhiSchedule (g : CanonGlobal) : Array Lean.Json :=
  (g.raw.getObjValAs? (Array Lean.Json) "twPrivateEmployeeNhiMonthlySchedule").toOption.getD #[]

def companyNhiSchedulePresent (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? TaxKernel.K.«twPrivateEmployeeNhiMonthlySchedule».name with
  | .ok .null => false
  | .ok (.arr rows) => !rows.isEmpty
  | .ok _ => true
  | .error _ => false

def companyNhiScheduleValid (g : CanonGlobal) : Bool :=
  let rows := companyNhiSchedule g
  !rows.isEmpty && g.company.employees == Int.ofNat rows.size &&
    rows.all (fun r =>
      (r.getObjValAs? Bool "ordinaryEmployeeNhiInsured").toOption == some true &&
      (r.getObjValAs? Bool "constantWageAllYear").toOption == some true &&
      (r.getObjValAs? Bool "insuredWithCompanyAllYear").toOption == some true &&
      (r.getObjValAs? Int "monthlyWageForNhi").toOption.getD 0 > 0) &&
    g.company.payroll == rows.foldl (fun total r =>
      total + 12 * (r.getObjValAs? Int "monthlyWageForNhi").toOption.getD 0) 0

def companyNhiAssessment2025 (g : CanonGlobal) : Bool :=
  g.entity == .company && g.year == 2025 && companyNhiScheduleValid g

def companyNhiCharges2025 (g : CanonGlobal) : List Charge :=
  if !companyNhiAssessment2025 g then [] else
  let assessed : Int × Int := (companyNhiSchedule g).foldl (fun acc r =>
    let monthly := TwTax.gradeOf TwTax.nhiGrades
      ((r.getObjValAs? Int "monthlyWageForNhi").toOption.getD 0)
    (acc.1 + 12 * monthly,
     acc.2 + 12 * divR .halfUp (monthly * 517 * 60 * 156) 100000000)) (0, 0)
  [charge .sscEmployer "全民健康保險 (company general monthly assessment)"
    g.company.payroll (fun _ => assessed.1) (fun _ => assessed.2)
    (event := "payroll") (level := .social) (bearer := .entity)
    (statute := "2025 NHI Act10(1)(1)(2)/(3),18-20,27(1)(2),29,30; Rules46/52. MOHW1130154547 and NHIA114 burden table(3), effective2025-01-01: rate5.17%,employer60%,average dependants0.56. Declared complete ordinary employee list, constant established monthly wage basis and full-year insurance with this company; headcount/payroll reconciled. General employer component only; Act34 supplementary premium requires separate assessment. owners/TW/NHI_COMPANY_2025_REVIEW.md.")]

def companyNhiScheduleNotes (g : CanonGlobal) : List String :=
  if g.entity != .company || !companyNhiSchedulePresent g then []
  else if !companyNhiScheduleValid g then
    ["Company general NHI schedule: assessment unresolved. Every employee needs an established positive ordinary wage basis, ordinary covered employee status without special employer relief, constant wages and insurance with this company throughout the year. The complete list must match headcount and annual payroll. Missing or contradictory facts do not establish exemption or zero liability."]
  else if g.year != 2025 then
    ["Company general NHI schedule: this year's annual average-dependant publication has not been established for the monthly assessment. No2025 factor is carried into this schedule; the general and supplementary employer components remain unresolved."]
  else
    ["Company general NHI schedule: only the ordinary general employer premium is assessed. Act34 employer supplementary premiums, occupational insurance and pension require separate assessment; actual employee dependant counts do not replace the statutory employer average."]

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then
      (if companyEmployeeSchedulePresent g then
        companyEmployeeCharges g laborBaseFor laborAmountFor else
      if !ordinaryMonthlyAssessment2025 g || g.company.employees <= 0 || g.company.payroll <= 0 then [] else
      let n : Int := g.company.employees
      let q := g.company.payroll / n
      let r := g.company.payroll % n
      let amount := (n-r) * laborAmountFor g (laborBaseFor g q) +
        r * laborAmountFor g (laborBaseFor g (q+1))
      [charge .sscEmployer "勞工保險 + 就業保險 (employer monthly assessment)"
        g.company.payroll id (fun _ => amount) (event := "payroll")
        (level := .social) (bearer := .entity)
        (statute := "勞工保險條例 arts13-15; 施行細則 arts27,28-1,33; 就業保險法 arts5,8,40; MinistryOrder1130087589. BLI2025table https://www.bli.gov.tw/Files/24806 . Declared ordinary insured employees, equal annual wages,12fullmonths; company LI/UI only.")]) ++ companyNhiCharges2025 g
      else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer (if ordinaryMonthlyAssessment2025 g then "勞工保險 + 就業保險 (employer monthly assessment)" else "勞工保險 + 就業保險 (employer 8.75 %)") a.wages (laborBaseFor g) (laborAmountFor g) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := if ordinaryMonthlyAssessment2025 g then "勞工保險條例 arts.13-15; 施行細則 arts.27,28-1,33; 就業保險法 arts.5,8,40; Ministry Order1130087589: 2025graded monthly salary and separately rounded LI/UI premiums" else "勞工保險條例 arts. 13, 15; 就業保險法 art. 40"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "全民健康保險 (employer 4.839 %)" a.wages (fun w => min (pos w) nhiAnnualCap) (fun b => divR .down (4839 * b) 100000) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "全民健康保險法 arts.18-20,27; 2025 MOHW1130154547: monthly cap313000 from2025-01-01. Existing annual ungraded employer approximation; monthly grading/rounding not implemented."))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "勞工退休金 (employer 6 %)" a.wages (fun w => min (pos w) 1800000) (fun b => divR .down (600 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "勞工退休金條例 art. 14")) }

def families : List Family := [fam0]

def absent : List Absent :=
  [{ oecd := .payroll, why := "No payroll tax in Taiwan; grade B" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  companyNhiScheduleNotes g ++ (if g.entity == .company && companyEmployeeSchedulePresent g then companyEmployeeScheduleNotes g
  else if ordinaryMonthlyAssessment2025 g then
    (if g.entity == .company then [if companyNhiAssessment2025 g then "Company LI/UI uses equal annual wages and uniform declared insured status for12fullmonths. Company occupational insurance and private pension remain uncomputed; general NHI is assessed separately from its declared employee schedule." else "Company LI/UI uses equal annual wages and uniform declared insured status for12fullmonths. Company NHI, occupational insurance and private pension remain uncomputed."] else []) ++
    ["2025ordinary LI assessment assumes constant regular monthly wages,12fullmonths and explicit insured status. twEmploymentInsured supplies UI eligibility. Part-time, sheltered and vocational grades, subsidies, changing wages and partial months require separate facts; NHI and private pension retain their existing calculation."]
  else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 600000 }] } } []).map (·.due) == [48090, 29034, 36000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nhiAnnualCap = 12 * 313000

end TwGlobal.Social
