import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# China: 个人所得税 of a resident individual, 2025

Statutes (国家法律法规数据库 flk.npc.gov.cn, the NPC's official database; files in `cn/law/`):
* 中华人民共和国个人所得税法 (7th amendment 2018-08-31, in force 2019-01-01; no later amendment in the database),
  docx sha256 903cc8d5…: art. 2 (综合所得 = wages + three labour-type incomes, annual), art. 3 (综合所得 3-45 %, 经营所得
  5-35 %, interest/dividends/rent/transfers "比例税率，税率为百分之二十"), art. 4 (7) basic pensions exempt, art. 6
  ("减除费用六万元以及专项扣除、专项附加扣除和依法确定的其他扣除"; rent "每次收入不超过四千元的，减除费用八百元；
  四千元以上的，减除百分之二十的费用"; donations up to "应纳税所得额百分之三十"), 税率表一 and 税率表二.
* 中华人民共和国个人所得税法实施条例 (2018-12-18), docx sha256 428d08b5…: art. 14 (rent "以一个月内取得的收入为
  一次"), art. 15 (business income of a person without 综合所得: "应当减除费用6万元"), art. 13 (deductions limited to
  the taxable income, no carry-forward), art. 19 (donation base before the donation).
* 专项附加扣除 for children (W5 review, 2026-11-20; texts in `cn/law/w5/`): 个人所得税专项附加扣除暂行办法
  (国发〔2018〕41号, gov.cn content_5351181, sha256 328e8a38…) 第五条 (子女教育 "按照每个子女每月1000元的标准定额扣除";
  "年满3岁至小学入学前处于学前教育阶段的子女，按本条第一款规定执行"), 第六条 ("父母可以选择由其中一方按扣除标准的100%扣除，
  也可以选择由双方分别按扣除标准的50%扣除"); 国发〔2022〕8号 (content_5682013, sha256 e37186ad…) 一、二 (3岁以下婴幼儿照护,
  same election); 国发〔2023〕13号 (content_6901206, sha256 e357548e…) 一、二 (both "由每个...每月1000元提高到2000元",
  "自2023年1月1日起实施"), no later change found.
Not reached (flagged): elderly support and the other 专项附加扣除 (no inputs), and the social insurance / housing fund
专项扣除 (rates by State Council decisions, bases by city notices). Preferential notices (listed
dividends held > 1 year, 10 % residential rent, the suspension of deposit-interest tax under art. 18) are not applied.
Unit: individual.
-/

namespace CnTax
open TaxKernel

/-- 税率表一 (综合所得): 3 % to 36 000, 10 % to 144 000, 20 % to 300 000, 25 % to 420 000, 30 % to 660 000, 35 % to
960 000, 45 % above. -/
def sched : Schedule :=
  Schedule.ofList [(0, 300), (36000, 1000), (144000, 2000), (300000, 2500), (420000, 3000), (660000, 3500), (960000, 4500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
/-- 税率表二 (经营所得): 5 % to 30 000, 10 % to 90 000, 20 % to 300 000, 30 % to 500 000, 35 % above. -/
def schedBiz : Schedule := Schedule.ofList [(0, 500), (30000, 1000), (90000, 2000), (300000, 3000), (500000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem schedBiz_valid : TaxKernel.Schedule.wf schedBiz = true := by decide
def basicDeduction : Int := 60000
def flatRate : Int := 2000
def donationPct : Int := 3000

def taxOn (s : Schedule) (x : Int) : Int := s.tax Rule.unitHalfUp (pos x)

/-- Rent of one month (art. 6 (4); 实施条例 art. 14): taxable part. -/
def rentTaxable (r : Int) : Int := if r ≤ 0 then 0 else if r ≤ 4000 then pos (r - 800) else r - divR .down (2000 * r) BP

/-- Art. 6 (1) and its second paragraph: "专项扣除，包括居民个人按照国家规定的范围和标准缴纳的基本养老保险、基本医疗保险、
失业保险等社会保险费和住房公积金等", deducted from the 综合所得 with the 60,000. The rates and the contribution base limits
are set locally (city notices; e.g. Beijing's 京人社发〔2026〕7号 sets the base limits only from July 2026: 36,348 / 7,270 a
month; the 2025 notice was not reached), so they are optional inputs: `cnSocialRate` (employee basic pension + medical +
unemployment, basis points of the base), `cnHousingFundRate` (basis points), `cnBaseCapMonthly`, `cnBaseFloorMonthly`
(yuan a month). Explicit Beijing ordinary employee salaries also have the statutory pension default below; other components remain input-driven. Wages are paid evenly over12months. -/
structure Special where
  siRate : Int := 0
  hfRate : Int := 0
  cap : Option Int := none
  floor : Option Int := none
  hfCap : Option Int := none
  hfFloor : Option Int := none

def contribBase (sp : Special) (m : Int) : Int :=
  let m1 := match sp.cap with | some c => min m c | none => m
  match sp.floor with | some f => max m1 f | none => m1

/-- The fund has its own locally prescribed bounds: Beijing annual notices 2024 no. 11,
2025 no. 13 and 2026 no. 6, clause II (住房公积金缴存基数上下限), distinguish its floor
from the social-insurance floor. Positive cnHousingFundBaseCapMonthly / cnHousingFundBaseFloorMonthly
supply those facts; absent/zero preserves the legacy common-base input. No municipality or period is inferred.
Official sources: https://gjj.beijing.gov.cn/web/zwgk61/2024zcwj/436433461/543368452/index.html
https://gjj.beijing.gov.cn/web/zwgk61/2024zcwj/436433461/743765441/index.html
https://gjj.beijing.gov.cn/web/zwgk61/2024zcwj/436433461/744103382/index.html
住房公积金管理条例 art. 16 and 北京住房公积金缴存管理办法 art. 19 use the prior-year average wage;
this calculator retains the existing even-pay proxy and supplied annual bounds, without a wage-history or
midyear calculation. Employee housing-fund payments remain included in the existing employeeSocial field. -/
def housingBase (sp : Special) (m : Int) : Int :=
  let cap := if sp.hfCap.isSome then sp.hfCap else sp.cap
  let floor := if sp.hfFloor.isSome then sp.hfFloor else sp.floor
  contribBase { sp with cap := cap, floor := floor } m

def positiveInput (c : HouseholdLine) (key : String) : Option Int :=
  match c.int? key with
  | some x => if x > 0 then some x else none
  | none => none

/-- Annual employee 专项扣除 (social insurance + housing fund) on wages `w`. -/
def special (sp : Special) (w : Int) : Int :=
  if w ≤ 0 then 0 else
  -- IIT Law art. 6(1): “以每一纳税年度的收入额…减除…专项扣除”.
  -- Preserve supplied social-rate fractions until the annual whole-CNY output (both rule years).
  divR .down (perPeriod 12 (fun m => sp.siRate * contribBase sp m +
    BP * divR .down (sp.hfRate * housingBase sp m) BP) w) BP


/-- 财税〔2006〕10号 II limits the deductible amount to actual payment and
12% of the worker's own assessed wage, capped at the supplied statutory city
limit. A contribution floor does not increase that deduction ceiling.
Both2025/2026; sources and conditions: owners/CN/FUND_ASSESSMENT_REVIEW.md. -/
def fundDeductible (sp : Special) (assessment : Int) : Int :=
  let actual := divR .down (sp.hfRate * housingBase sp assessment) BP
  let cap := if sp.hfCap.isSome then sp.hfCap else sp.cap
  let wage := match cap with | some c => min (pos assessment) c | none => pos assessment
  min actual (divR .down (1200 * wage) BP)

/-- 财税〔2006〕10号 II: "不超过职工本人上一年度月平均工资12%".
Apply the deduction ceiling to the same even-pay assessment proxy used for the
payment when a prior-year assessment is absent; a payment floor cannot increase
that ceiling. Both2025/2026; actual prior-year wage remains an optional input.
Official source/version/hash: owners/CN/FUND_PROXY_CEILING_REVIEW.md. -/
def specialDeduction (sp : Special) (w : Int) : Int :=
  if w <= 0 then 0 else
  divR .down (perPeriod 12 (fun m => sp.siRate * contribBase sp m +
    BP * fundDeductible sp m) w) BP

/-- IIT Law art.6: annual deduction of qualifying contributions. Optional calendar
bounds represent the distinct effective periods in Beijing notices 2024No12,
2025No11 and 2026No7 I, and the fund annual notices II. Rates remain supplied
inputs. No municipality or prior assessed wage is inferred; the existing even-pay
and whole-CNY conventions remain. Sources: owners/CN/PAYROLL_PERIOD_REVIEW.md. -/
def specialOf (c : HouseholdLine) : Special :=
  { siRate := (c.int? "cnSocialRate").getD 0, hfRate := (c.int? "cnHousingFundRate").getD 0,
    cap := c.int? "cnBaseCapMonthly", floor := c.int? "cnBaseFloorMonthly",
    hfCap := positiveInput c "cnHousingFundBaseCapMonthly",
    hfFloor := positiveInput c "cnHousingFundBaseFloorMonthly" }

def periodSpecial (sp : Special) (j : Lean.Json) : Special :=
  let bound (key : String) (fallback : Option Int) :=
    let x := intField j key
    if x > 0 then some x else fallback
  { sp with
    cap := bound "cnBaseCapMonthly" sp.cap,
    floor := bound "cnBaseFloorMonthly" sp.floor,
    hfCap := bound "cnHousingFundBaseCapMonthly" sp.hfCap,
    hfFloor := bound "cnHousingFundBaseFloorMonthly" sp.hfFloor }

def periodContains (j : Lean.Json) (month : Int) : Bool :=
  decide (TaxKernel.K.«fromMonth».int j <= month ∧ month <= TaxKernel.K.«toMonth».int j)

def periodBoundValid (j : Lean.Json) (key : String) : Bool :=
  match j.getObjVal? key with
  | .error _ => true
  | .ok x => match x.getInt? with
    | .ok n => decide (0 <= n)
    | .error _ => false

def orderedBounds (lo hi : Option Int) : Bool :=
  match lo, hi with
  | some l, some h => decide (l <= h)
  | _, _ => true

def payrollPeriodsReady (c : HouseholdLine) (sp : Special) : Bool :=
  let ps := (TaxKernel.K.«cnPayrollPeriods».arr c.raw).toList
  !ps.isEmpty && ps.all (fun j =>
    let a := TaxKernel.K.«fromMonth».int j
    let b := TaxKernel.K.«toMonth».int j
    let s := periodSpecial sp j
    decide (1 <= a ∧ a <= b ∧ b <= 12) &&
      ["cnBaseCapMonthly", "cnBaseFloorMonthly", "cnHousingFundBaseCapMonthly",
       "cnHousingFundBaseFloorMonthly"].all (periodBoundValid j) &&
      orderedBounds s.floor s.cap &&
      orderedBounds (s.hfFloor.or s.floor) (s.hfCap.or s.cap)) &&
    (List.range 12).all (fun n => (ps.filter (fun j => periodContains j (Int.ofNat (n + 1)))).length == 1)

/-- Positive own assessment wage, with the old current-pay proxy as fallback.
住房公积金管理条例 art.16; Beijing management measure arts.17-20.
Zero/absent is neutral. Sources: owners/CN/FUND_ASSESSMENT_REVIEW.md. -/
def fundAssessment (j : Lean.Json) (fallback : Int) : Int :=
  let x := TaxKernel.K.«cnHousingFundAssessmentMonthly».int j
  if x > 0 then x else fallback

/-- Positive employee social-insurance assessment wage before local bounds.
Beijing pension decree183 art.12; unemployment implementation129 art.6(1);
medical regulation art.10; qualified deduction 财税〔2006〕10号 I.
Both2025/2026, explicit locality/status/period inputs; no new rate default.
Sources and conditions: owners/CN/SOCIAL_ASSESSMENT_REVIEW.md. -/
def socialAssessment (j : Lean.Json) (fallback : Int) : Int :=
  let x := TaxKernel.K.«cnSocialAssessmentMonthly».int j
  if x > 0 then x else fallback

/-- IIT Law art6(1), Beijing decree183 art12: ordinary covered employees pay
"按照8%的比例缴纳基本养老保险费"; deductible statutory payment, both2025/2026.
Explicit municipality and ordinary full-year employment-pay scope; explicit rate overrides.
Official sources/hashes/conditions: owners/CN/EMPLOYEE_PENSION_DEFAULT_REVIEW.md. -/
def beijingEmployeePensionDefault (c : HouseholdLine) : Bool :=
  c.str? "region" == some "CN-BJ" && (c.year == 2025 || c.year == 2026) &&
    (c.int? "cnSocialRate").isNone

def beijingEmployeePensionPeriod (c : HouseholdLine) (i : Nat) (s : Special) : Special :=
  if !beijingEmployeePensionDefault c then s else
    -- HRSS2026-11-06 history: "养老、失业、工伤缴费基数上限", pension "缴费基数下限".
    let bounds : Int × Int := if c.year == 2025 then
      -- "2024.07-2025.06 35283 6821"; "2025.07-2026.06 35811 7162".
      (if i < 6 then (6821, 35283) else (7162, 35811))
      -- "2025.07-2026.06 35811 7162"; "2026.07-2027.06 36348 7270".
      else (if i < 6 then (7162, 35811) else (7270, 36348))
    { s with siRate := 800, floor := s.floor.or (some bounds.1), cap := s.cap.or (some bounds.2) }

def payrollContribution (c : HouseholdLine) (sp : Special) (w : Int) (deductible : Bool)
    (adultIndex : Nat := 0) : Int :=
  let adult := (TaxKernel.K.«adults».arr c.raw).getD adultIndex Lean.Json.null
  -- Beijing decree183 art12 and NBS Order1 arts4(3)/7: "奖金" is employment pay,
  -- including a recurring bonus with no other cash salary. Both2025/2026.
  -- Source/hash/conditions: owners/CN/BONUS_EMPLOYEE_ASSESSMENT_REVIEW.md.
  let bonus := if beijingEmployeePensionDefault c then pos (TaxKernel.K.«annualBonus».int adult) else 0
  if w <= 0 && bonus <= 0 then 0 else
    let ready := payrollPeriodsReady c sp
    let ps := (TaxKernel.K.«cnPayrollPeriods».arr c.raw).toList
    -- IIT Law art. 6(1), annual qualifying deductions: retain social-rate precision
    -- across months; municipal component payment rounding remains outside this rate/base proxy.
    divR .down (perPeriodIdx 12 (fun i m =>
      let j := if ready then
        (ps.find? (fun j => periodContains j (Int.ofNat (i + 1)))).getD Lean.Json.null
        else Lean.Json.null
      let s := periodSpecial sp j
      let personal := (TaxKernel.K.«adultAssessments».arr j).getD adultIndex Lean.Json.null
      let socialSp := beijingEmployeePensionPeriod c i s
      -- NBS Order1 arts4(3)/7 "奖金": steady assessment remuneration includes annual employment bonus.
      let bonusMonth := bonus / 12 + (if i == 11 then bonus % 12 else 0)
      let socialWage := socialAssessment personal (socialAssessment adult (m + bonusMonth))
      let wage := fundAssessment personal (fundAssessment adult m)
      -- 财税〔2006〕10号 II: "不超过职工本人上一年度月平均工资12%".
      -- The ceiling also applies to the existing even-pay assessment proxy;
      -- contribution floors affect payment, not the own-wage deduction ceiling.
      let fund := if w <= 0 then 0 else if deductible then
          fundDeductible s wage
        else divR .down (s.hfRate * housingBase s wage) BP
      socialSp.siRate * contribBase socialSp socialWage + BP * fund) (pos w)) BP

def fundAssessmentWarnings (c : HouseholdLine) : List String :=
  let ps := if payrollPeriodsReady c (specialOf c) then
      (TaxKernel.K.«cnPayrollPeriods».arr c.raw).toList else []
  c.adults.zipIdx.filterMap fun (a, i) =>
    let adult := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
    let supplied := fundAssessment adult 0 > 0 || ps.any (fun p =>
      fundAssessment ((TaxKernel.K.«adultAssessments».arr p).getD i Lean.Json.null) 0 > 0)
    if !supplied then none else
    if a.wages <= 0 then
      some s!"2100/1100 grade C: fund assessment supplied for adult {i + 1} without positive annual wages; insured payment periods and non-wage deductions not computed"
    else
      some s!"CN fund assessment, adult {i + 1}: supplied ordinary assessed wage before local bounds; actual payment and statutory deduction ceiling calculated separately; prior wage history, approved payment reductions, new-hire status and component rounding not reconstructed"

def socialAssessmentWarnings (c : HouseholdLine) : List String :=
  let ps := if payrollPeriodsReady c (specialOf c) then
      (TaxKernel.K.«cnPayrollPeriods».arr c.raw).toList else []
  c.adults.zipIdx.filterMap fun (a, i) =>
    let adult := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
    let supplied := socialAssessment adult 0 > 0 || ps.any (fun p =>
      socialAssessment ((TaxKernel.K.«adultAssessments».arr p).getD i Lean.Json.null) 0 > 0)
    if !supplied then none else
    -- Beijing decree183 art12 / NBS Order1 arts4(3),7: assessed employment bonuses qualify.
    if a.wages <= 0 && !(beijingEmployeePensionDefault c && TaxKernel.K.«annualBonus».int adult > 0) then
      some s!"2100/1100 grade C: social assessment supplied for adult {i + 1} without positive annual wages; insured payment periods and non-wage deductions not computed"
    else
      some s!"CN social assessment, adult {i + 1}: supplied statutory wage before local bounds for the selected employee components; fund basis separate; wage history, insured-status changes, special assessment categories and component rounding not reconstructed"

def payrollPeriodWarnings (c : HouseholdLine) : List String :=
  if (TaxKernel.K.«cnPayrollPeriods».arr c.raw).isEmpty then [] else
  if payrollPeriodsReady c (specialOf c) then
    ["CN payroll: supplied calendar-period social/fund bounds applied; existing even-pay assessment proxy and whole-CNY rounding retained; prior assessed wages, insurance-status changes and medical mutual-fund treatment not reconstructed"]
  else
    ["2100/1100 grade C: cnPayrollPeriods must cover months 1-12 exactly once with valid ordered bounds; monthly calculation unresolved, legacy annual-input calculation retained"]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard special {} 240000 = 0
#guard special { siRate := 1050, hfRate := 1200, cap := some 36348, floor := some 7270 } 1200000 =
  divR .down (12 * 1050 * 36348) BP + 12 * divR .down (1200 * 36348) BP

/-- 子女教育 / 3岁以下婴幼儿照护 (国发〔2023〕13号 一、二): 2,000 yuan a month for each child, i.e. 24,000 a year. A child
under 3 takes the infant-care deduction, a child of 3 or more the education deduction (第五条: from 3, pre-school then
全日制学历教育; the grid's children, 0-17, are taken to be in education); the same amount either way. The age is the
household's (one age for the year: the months around a third birthday or a birth are not split). -/
def childMonthly : Int := 2000
/- The deductions are claimed: 暂行办法 第二十五条 "纳税人首次享受专项附加扣除，应当将专项附加扣除相关信息提交扣缴义务人或者税务机关"; `cnChildDeduction` = false
models a household that claims none (default true: claimed). -/
/-- 暂行办法 art. 25 requires submitting the deduction information; the 2022 infant-care notice
clause III applies those reporting rules to infant care as well. `cnChildDeductionNotClaimed = true`
on an individual child records that no deduction for that child is claimed. Absent/false retains the
existing claim assumption. This neither limits the number of eligible children nor changes the rate. -/
def claimedChildren (c : HouseholdLine) : Nat :=
  let rawChildren := TaxKernel.K.«children».arr c.raw
  ((c.children.zip (List.range c.children.length)).filter fun (_, i) =>
    !TaxKernel.K.«cnChildDeductionNotClaimed».bool (rawChildren[i]?.getD Lean.Json.null)).length

def childAnnual (c : HouseholdLine) : Int :=
  if (c.bool? "cnChildDeduction").getD true then 12 * childMonthly * claimedChildren c else 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 12 * childMonthly = 24000

/- IITLaw arts2/6/9/11 (2018-08-31; both2025/2026):
“劳务报酬所得、稿酬所得、特许权使用费所得以收入减除百分之二十的费用后的余额为收入额。
稿酬所得的收入额减按百分之七十计算。” Annual income amount is80%/56%/80%.
These are each adult's legally classified gross receipts, separate from payroll wages.
Source hashes, original definitions and precision/scope limits: owners/CN/COMPREHENSIVE_REVIEW.md. -/
def otherComprehensiveKeys : List String :=
  ["cnLabourRemunerationGross", "cnAuthorRemunerationGross", "cnRoyaltiesGross"]

/-- IIT arts2(1)/3(1)/6(1): ordinary employment share remuneration joins
comprehensive income. 公告2023年第25号 I requires qualifying listed-company
incentive conditions; II annual aggregation; III through2027. The flag declares
all statutory qualification facts, not merely that an award exists. Both2025/2026.
Source/conditions: owners/CN/EMPLOYEE_SHARE_QUALIFICATION_REVIEW.md. -/
def listedShareIncentiveEligible (j : Lean.Json) : Bool :=
  TaxKernel.K.«cnListedEquityIncentiveEligible».bool j

def ordinaryEmployeeShareBenefit (j : Lean.Json) : Int :=
  if listedShareIncentiveEligible j then 0 else pos (TaxKernel.K.«employeeShareBenefit».int j)

def otherComprehensivePresent (j : Lean.Json) : Bool :=
  otherComprehensiveKeys.any (fun k => intField j k > 0) || ordinaryEmployeeShareBenefit j > 0

def otherComprehensive (j : Lean.Json) : Int :=
  ordinaryEmployeeShareBenefit j +
  (80 * pos (TaxKernel.K.«cnLabourRemunerationGross».int j) +
   56 * pos (TaxKernel.K.«cnAuthorRemunerationGross».int j) +
   80 * pos (TaxKernel.K.«cnRoyaltiesGross».int j)) / 100

def otherComprehensiveWarnings (c : HouseholdLine) : List String :=
  (TaxKernel.K.«adults».arr c.raw).toList.zipIdx.flatMap fun (a, i) =>
    let receipts := if otherComprehensiveKeys.any (fun k => intField a k < 0) || TaxKernel.K.«employeeShareBenefit».int a < 0 then
        [s!"1100 grade C: adult {i + 1} has negative classified comprehensive receipts; negative values not used"]
      else if otherComprehensiveKeys.any (fun k => intField a k > 0) then
        [s!"1100 adult {i + 1}: annual resident labour/author/royalty gross receipts included under IITLaw arts2/6; classification is an input fact; withholding, foreign credits and special exemptions not computed; annual income amount floored to whole CNY"]
      else []
    receipts ++ (if TaxKernel.K.«employeeShareBenefit».int a <= 0 then [] else
      if listedShareIncentiveEligible a then
        [s!"1100 adult {i + 1}: separate listed-company incentive treatment under Announcement2023No25 I-III requires caller-declared resident/plan/award qualification under its referenced provisions and the combined annual taxable award amount; valuation, vesting, withholding and payment deferral not reconstructed"]
      else
        [s!"1100 adult {i + 1}: ordinary employeeShareBenefit included in comprehensive employment income in full; taxable valuation/receipt are supplied facts. Social-insurance assessment of noncash awards is not reconstructed from the award value; use separate statutory assessed-pay inputs."])

/-- 公告2024年第21号 I: “按照12000元/年的限额标准，在综合所得或经营所得中据实扣除”.
II requires the platform voucher. Actual per-adult payments are assigned to one
income head; simultaneous positive selections are unresolved, not deducted twice.
Both2025/2026; source/conditions: owners/CN/PERSONAL_PENSION_BUSINESS_REVIEW.md. -/
def personalPensionSelectionConflict (a : Lean.Json) : Bool :=
  TaxKernel.K.«cnPersonalPensionComprehensivePaid».int a > 0 && TaxKernel.K.«cnPersonalPensionBusinessPaid».int a > 0

def personalPensionComprehensive (a : Lean.Json) : Int :=
  if personalPensionSelectionConflict a then 0 else min (pos (TaxKernel.K.«cnPersonalPensionComprehensivePaid».int a)) 12000

def personalPensionBusiness (a : Lean.Json) : Int :=
  if personalPensionSelectionConflict a then 0 else min (pos (TaxKernel.K.«cnPersonalPensionBusinessPaid».int a)) 12000

def personalPensionWarnings (c : HouseholdLine) : List String :=
  (TaxKernel.K.«adults».arr c.raw).toList.zipIdx.flatMap fun (a, i) =>
    if personalPensionSelectionConflict a then
      [s!"1100 grade C: adult {i + 1} has positive personal-pension selections for both comprehensive and business income; allocation not computed, neither deduction applied"]
    else if TaxKernel.K.«cnPersonalPensionComprehensivePaid».int a < 0 || TaxKernel.K.«cnPersonalPensionBusinessPaid».int a < 0 then
      [s!"1100 grade C: adult {i + 1} has a negative personal-pension payment; no deduction computed from that value"]
    else if TaxKernel.K.«cnPersonalPensionComprehensivePaid».int a > 0 || TaxKernel.K.«cnPersonalPensionBusinessPaid».int a > 0 then
      [s!"1100 adult {i + 1}: actual qualified personal-pension contributions selected for one income head, annual personal limit12000; platform voucher/payment-year/person facts supplied; business requires annual net income or the supported single-owner record; unused-cap transfers, investments and withholding credits not computed"]
    else []

/-- 财政部 税务总局公告2019年第99号 III(2): “当年经营所得应纳税所得额的百分之三十”.
III(3) permits taxpayer allocation; VI(4) excludes deemed assessment. This per-adult
amount is a qualified ordinary donation allocated to actual annual net business income,
not included in expenses, another head or a revenue record. Both2025/2026.
Source, original quotes and conditions: owners/CN/NET_BUSINESS_DONATION_REVIEW.md. -/
def netBusinessDonation (a : Lean.Json) : Int :=
  pos (TaxKernel.K.«cnBusinessCharitable».int a)

def netBusinessDonationWarnings (c : HouseholdLine) : List String :=
  (TaxKernel.K.«adults».arr c.raw).toList.zipIdx.flatMap fun (a, i) =>
    if TaxKernel.K.«cnBusinessCharitable».int a < 0 then
      [s!"1100 grade C: adult {i + 1} has a negative allocated business donation; that amount is not deducted"]
    else if netBusinessDonation a > 0 then
      if TaxKernel.K.«selfEmployment».int a <= 0 then
        [s!"1100 grade C: adult {i + 1} has an allocated net-business donation without positive annual net business income; no deduction on other income paths"]
      else
        [s!"1100 adult {i + 1}: ordinary qualified donation allocated to actual annual net business income, capped at30% of the pre-donation taxable base; recipient, year, valuation, ownership and receipts are input facts; amount excludes costs and other claims; deemed assessment, full deductions and cross-head transfers not computed"]
    else []

/-- 国发〔2018〕41号 arts11–13/25/30: “累计超过15000元的部分…在80000元限额内据实扣除”.
Actual catalogue-covered annual expenses after basic-insurance reimbursement,
claimed by this adult patient. National, both2025/2026; original sources and conditions:
owners/CN/MEDICAL_SELF_CLAIM_REVIEW.md. No unused carry-forward or patient pooling. -/
def medicalSelfClaimAmount (a : Lean.Json) : Int :=
  ((a.getObjValD TaxKernel.K.«cnMedicalSelfClaimOutOfPocket».name).getInt?.toOption).getD 0

def medicalSelfClaim (a : Lean.Json) : Int :=
  min (pos (medicalSelfClaimAmount a - 15000)) 80000

def medicalSelfClaimWarnings (c : HouseholdLine) : List String :=
  (TaxKernel.K.«adults».arr c.raw).toList.zipIdx.flatMap fun (a, i) =>
    let v := a.getObjValD TaxKernel.K.«cnMedicalSelfClaimOutOfPocket».name
    if v == Lean.Json.null || v == Lean.Json.bool false || v == Lean.Json.str "" ||
        v.getInt?.toOption == some 0 then []
    else match v.getInt?.toOption with
    | some amount =>
      if amount < 0 then
        [s!"1100 grade C: adult {i + 1} has negative self-claimed medical expenditure; no deduction from that value"]
      else
        [s!"1100 adult {i + 1}: self-claimed annual medical expenditure means basic-insurance-catalogue out-of-pocket cost after reimbursement; separate patient threshold15000/cap80000, annual settlement only; source/evidence/year/claim facts supplied; spouse transfers and child-patient claims not computed"]
    | none => [s!"1100 grade C: adult {i + 1} self-claimed medical expenditure must be a whole-CNY amount; invalid value not deducted"]

/-- L057 (reviewer D5 2026-12-12): whose medical cost (`patient`: "adult" / "child"; the reader admits no other); was a
String compared in the one-claim-per-patient check. -/
inductive CnPatient where
  | adult | child
  deriving Repr, BEq, DecidableEq, Inhabited

/-- 国发〔2018〕41号 art12: “可以选择由本人或者其配偶扣除”,
“未成年子女…由其父母一方扣除”, “分别计算扣除额”.
Civil Code art17: “不满十八周岁的自然人为未成年人”.
One annual total per patient, with an explicit claimant. Both2025/2026;
original sources, hashes and conditions: owners/CN/MEDICAL_FAMILY_REVIEW.md. -/
structure MedicalElection where
  patient : CnPatient
  patientIndex : Nat
  claimant : Nat
  amount : Int

def medicalFamilyRequested (c : HouseholdLine) : Bool :=
  let v := c.raw.getObjValD TaxKernel.K.«cnMedicalClaims».name
  if v == Lean.Json.null || v == Lean.Json.bool false || v == Lean.Json.str "" ||
      v.getInt?.toOption == some 0 then false else
  match v.getArr?.toOption with
  | none => true
  | some xs => xs.any (fun j => (j.getObjValD TaxKernel.K.«outOfPocket».name).getInt?.toOption != some 0)

def medicalFamilyRows (c : HouseholdLine) : List Lean.Json :=
  (TaxKernel.K.«cnMedicalClaims».arr c.raw).toList.filter
    (fun j => (j.getObjValD TaxKernel.K.«outOfPocket».name).getInt?.toOption != some 0)

def medicalFamilyElection (c : HouseholdLine) (j : Lean.Json) : Option MedicalElection := do
  let amount ← (j.getObjValD TaxKernel.K.«outOfPocket».name).getInt?.toOption
  let p ← (j.getObjValD TaxKernel.K.«patientIndex».name).getInt?.toOption
  let claimant ← (j.getObjValD TaxKernel.K.«claimant».name).getInt?.toOption
  if amount <= 0 || p < 0 || claimant < 0 || claimant.toNat >= c.adults.length then none else pure ()
  let patient := (j.getObjValD TaxKernel.K.«patient».name).getStr?.toOption.getD ""
  if patient == "adult" then
    if p.toNat >= c.adults.length then none else pure ()
    if p != claimant && !(c.married && c.adults.length == 2) then none else pure ()
    if medicalSelfClaimAmount ((TaxKernel.K.«adults».arr c.raw).getD p.toNat Lean.Json.null) > 0 then none else pure ()
  else if patient == "child" then
    let child ← (TaxKernel.K.«children».arr c.raw)[p.toNat]?
    let age ← (child.getObjValD TaxKernel.K.«age».name).getInt?.toOption
    if age < 0 || age >= 18 then none else pure ()
  else none
  some { patient := if patient == "adult" then .adult else .child, patientIndex := p.toNat, claimant := claimant.toNat, amount }

def medicalFamilyElections (c : HouseholdLine) : List MedicalElection :=
  (medicalFamilyRows c).filterMap (medicalFamilyElection c)

def medicalFamilyReady (c : HouseholdLine) : Bool :=
  (c.raw.getObjValD TaxKernel.K.«cnMedicalClaims».name).getArr?.toOption.isSome &&
    let rows := medicalFamilyRows c
    let claims := medicalFamilyElections c
    claims.length == rows.length && claims.all (fun a =>
      (claims.filter (fun b => a.patient == b.patient && a.patientIndex == b.patientIndex)).length == 1)

/-- Art11: “累计超过15000元的部分…在80000元限额内据实扣除”; per patient. -/
def medicalFamilyDeduction (c : HouseholdLine) (i : Nat) : Int :=
  if !medicalFamilyReady c then 0 else
    sumInts ((medicalFamilyElections c).filterMap (fun a =>
      if a.claimant == i then some (min (pos (a.amount - 15000)) 80000) else none))

def medicalFamilyWarnings (c : HouseholdLine) : List String :=
  if !medicalFamilyRequested c then [] else if !medicalFamilyReady c then
    ["1100 grade C: cnMedicalClaims needs unique patient annual totals, positive whole-CNY net catalogue expenses, actual patient/claimant indices, spouse status for adult transfers and a minor child for a parent claim; duplicate patients or a concurrent self claim make this array unresolved; no array deduction applied, existing self claims retained"]
  else
    ["1100 medical family claims: explicit patient/claimant election, separate threshold15000/cap80000 for each patient; resident annual settlement and qualifying relationship/expense-year/catalogue/reimbursement/evidence facts supplied; no automatic election, monthly withholding, age-transition reconstruction or unused carry-forward"]

/-- 国发〔2018〕41号 arts8–9/25/30: “每月400元定额扣除”,
“同一学历（学位）继续教育的扣除期限不能超过48个月”.
Actual own claim for one education period in China, both2025/2026.
Source/condition map: owners/CN/CONTINUING_DEGREE_REVIEW.md. -/
def continuingDegreeRequested (a : Lean.Json) : Bool :=
  let j := a.getObjValD TaxKernel.K.«cnContinuingDegreeSelf».name
  j != Lean.Json.null && j != Lean.Json.bool false && j != Lean.Json.str "" &&
    j != Lean.Json.arr #[] && j != Lean.Json.mkObj [] &&
    j.getInt?.toOption != some 0 && (j.getObjValD TaxKernel.K.«monthsInYear».name).getInt?.toOption != some 0

def continuingDegreeMonths (a : Lean.Json) : Option Int := do
  let j := a.getObjValD TaxKernel.K.«cnContinuingDegreeSelf».name
  let country ← (j.getObjValD TaxKernel.K.«studyCountry».name).getStr?.toOption
  let months ← (j.getObjValD TaxKernel.K.«monthsInYear».name).getInt?.toOption
  let prior ← (j.getObjValD TaxKernel.K.«priorPeriodMonths».name).getInt?.toOption
  if country != "CN" || months < 0 || months > 12 || prior < 0 then none else
    some (min months (pos (48 - prior)))

def continuingDegreeDeduction (a : Lean.Json) : Int :=
  400 * (continuingDegreeMonths a).getD 0

def continuingDegreeWarnings (c : HouseholdLine) : List String :=
  (TaxKernel.K.«adults».arr c.raw).toList.zipIdx.flatMap fun (a, i) =>
    if !continuingDegreeRequested a then [] else
    match continuingDegreeMonths a with
    | none => [s!"1100 grade C: adult {i + 1} continuing-degree self claim needs China study location, integer current-year months0..12 and nonnegative preceding months of the same education period; no deduction from invalid/unsupported facts"]
    | some months => [s!"1100 adult {i + 1}: continuing-degree own claim uses {months} months at400, lifetime48-month limit for the same period; actual qualification/year/period/evidence and exclusive self election supplied; parental claims, multiple programmes and certificate relief not computed"]

/-- 国发〔2018〕41号 art8: “在取得相关证书的当年，按照3600元定额扣除”.
Arts10/25/30 require certificate evidence, reporting and no unused carry-forward.
One actual qualifying certificate with expense; national, both2025/2026.
Source and conditions: owners/CN/CONTINUING_CERTIFICATE_REVIEW.md. -/
def continuingCertificateRequested (a : Lean.Json) : Bool :=
  let j := a.getObjValD TaxKernel.K.«cnContinuingCertificateSelf».name
  j != Lean.Json.null && j != Lean.Json.bool false && j != Lean.Json.str "" &&
    j != Lean.Json.arr #[] && j != Lean.Json.mkObj [] &&
    j.getInt?.toOption != some 0 && (j.getObjValD TaxKernel.K.«educationExpense».name).getInt?.toOption != some 0

def continuingCertificateValue (year : Nat) (a : Lean.Json) : Option Int := do
  let j := a.getObjValD TaxKernel.K.«cnContinuingCertificateSelf».name
  let category ← (j.getObjValD TaxKernel.K.«category».name).getStr?.toOption
  let awarded ← (j.getObjValD TaxKernel.K.«certificateYear».name).getInt?.toOption
  let expense ← (j.getObjValD TaxKernel.K.«educationExpense».name).getInt?.toOption
  if !["skills", "professionalTechnical"].contains category || awarded < 1 || expense < 0 then none else
    some (if awarded == Int.ofNat year && expense > 0 then 3600 else 0)

def continuingCertificateDeduction (year : Nat) (a : Lean.Json) : Int :=
  (continuingCertificateValue year a).getD 0

def continuingCertificateWarnings (c : HouseholdLine) : List String :=
  (TaxKernel.K.«adults».arr c.raw).toList.zipIdx.flatMap fun (a, i) =>
    if !continuingCertificateRequested a then [] else
    match continuingCertificateValue c.year a with
    | none => [s!"1100 grade C: adult {i + 1} continuing-certificate own claim needs a statutory qualification category, integer award year and nonnegative actual education expense; invalid facts add no deduction"]
    | some value => [s!"1100 adult {i + 1}: continuing-certificate own deduction {value}, fixed3600 only in the actual award year; eligible catalogue classification, expense, person, certificate and reporting are input facts; multiple certificates and parent transfers not computed"]

/-- 国发〔2023〕13号 III/V: “每月3000元”, non-only-child share “不能超过每月1500元”.
国发〔2018〕41号 arts22–23: one allowance for one or more dependents; “年满60岁”,
grandparents' children all deceased. National, both2025/2026.
Original Chinese, source hashes, versions and conditions: owners/CN/ELDER_SUPPORT_REVIEW.md. -/
def elderSupportRequested (a : Lean.Json) : Bool :=
  let j := a.getObjValD TaxKernel.K.«cnElderSupportSelf».name
  j != Lean.Json.null && j != Lean.Json.bool false && j != Lean.Json.str "" &&
    j != Lean.Json.arr #[] && j != Lean.Json.mkObj [] && j.getInt?.toOption != some 0 &&
    (j.getObjValD TaxKernel.K.«eligibleMonths».name).getInt?.toOption != some 0 &&
    (j.getObjValD TaxKernel.K.«supportExpense».name).getInt?.toOption != some 0

def elderDependent (j : Lean.Json) : Option Bool := do
  let relation ← (j.getObjValD TaxKernel.K.«relationship».name).getStr?.toOption
  let age ← (j.getObjValD TaxKernel.K.«age».name).getInt?.toOption
  if age < 0 then none else if relation == "parent" then some (age >= 60) else
  if relation != "grandparent" then none else do
    let living ← (j.getObjValD TaxKernel.K.«livingChildren».name).getInt?.toOption
    if living < 0 then none else some (age >= 60 && living == 0)

def elderMonthlyShare (j : Lean.Json) : Option Int := do
  let onlyChild ← (j.getObjValD TaxKernel.K.«onlyChild».name).getBool?.toOption
  if onlyChild then return 3000
  let alloc := j.getObjValD TaxKernel.K.«allocation».name
  let method ← (alloc.getObjValD TaxKernel.K.«method».name).getStr?.toOption
  let raw ← (alloc.getObjValD TaxKernel.K.«shares».name).getArr?.toOption
  let shares ← raw.toList.mapM (fun x => x.getInt?.toOption)
  let who ← (alloc.getObjValD TaxKernel.K.«claimantIndex».name).getInt?.toOption
  if shares.length < 2 || shares.any (fun x => x < 0 || x > 1500) || sumInts shares > 3000 ||
      who < 0 || who >= Int.ofNat shares.length then none else do
  if method == "equal" then
    if shares.any (fun x => x != shares.headD 0) then none else some (shares[who.toNat]!)
  else if ["agreed", "designated"].contains method then
    let written ← (alloc.getObjValD TaxKernel.K.«writtenAgreement».name).getBool?.toOption
    if written then some (shares[who.toNat]!) else none
  else none

def elderSupportValue (a : Lean.Json) : Option Int := do
  let j := a.getObjValD TaxKernel.K.«cnElderSupportSelf».name
  let months ← (j.getObjValD TaxKernel.K.«eligibleMonths».name).getInt?.toOption
  let expense ← (j.getObjValD TaxKernel.K.«supportExpense».name).getInt?.toOption
  let raw ← (j.getObjValD TaxKernel.K.«dependents».name).getArr?.toOption
  let eligible ← raw.toList.mapM elderDependent
  let monthly ← elderMonthlyShare j
  if months < 0 || months > 12 || expense < 0 then none else
    some (if expense > 0 && eligible.any id then months * monthly else 0)

def elderSupportDeduction (a : Lean.Json) : Int := (elderSupportValue a).getD 0

def elderSupportWarnings (c : HouseholdLine) : List String :=
  (TaxKernel.K.«adults».arr c.raw).toList.zipIdx.flatMap fun (a, i) =>
    if !elderSupportRequested a then [] else
    match elderSupportValue a with
    | none => [s!"1100 grade C: adult {i + 1} elderly-support own claim has missing/invalid dependency, period or sibling-allocation facts; no deduction from this record"]
    | some amount => [s!"1100 adult {i + 1}: elderly-support own annual deduction {amount}; one allowance across eligible dependents,3000 monthly total and1500 per shared claimant; actual eligible-period age/relationships/expenses and operative unchanged annual allocation/evidence supplied; dates and cross-household duplicate claims not reconstructed"]

/-- 国发〔2018〕41号 art14: “每月1000元”, “最长不超过240个月”,
“只能享受一次”; art15 one full claimant and purchaser's100% premarital election;
art20 excludes simultaneous spouse rental relief. National, both2025/2026.
Actual qualifying period/history/election facts; full source map in
owners/CN/HOME_LOAN_INTEREST_REVIEW.md. -/
def homeLoanRequested (c : HouseholdLine) : Bool :=
  let j := c.raw.getObjValD TaxKernel.K.«cnHomeLoanInterest».name
  j != Lean.Json.null && j != Lean.Json.bool false && j != Lean.Json.str "" &&
    j != Lean.Json.arr #[] && j != Lean.Json.mkObj [] && j.getInt?.toOption != some 0 &&
    (j.getObjValD TaxKernel.K.«eligibleMonths».name).getInt?.toOption != some 0 &&
    (j.getObjValD TaxKernel.K.«interestExpense».name).getInt?.toOption != some 0

def homeLoanElection (c : HouseholdLine) : Option (Nat × Int) := do
  let n := c.adults.length
  if !((n == 1 && !c.married) || (n == 2 && c.married)) then none else do
  let j := c.raw.getObjValD TaxKernel.K.«cnHomeLoanInterest».name
  let country ← (j.getObjValD TaxKernel.K.«housingCountry».name).getStr?.toOption
  let lender ← (j.getObjValD TaxKernel.K.«lender».name).getStr?.toOption
  let rate ← (j.getObjValD TaxKernel.K.«rateClass».name).getStr?.toOption
  let borrower ← (j.getObjValD TaxKernel.K.«borrower».name).getInt?.toOption
  let owner ← (j.getObjValD TaxKernel.K.«owner».name).getInt?.toOption
  let claimant ← (j.getObjValD TaxKernel.K.«claimant».name).getInt?.toOption
  let months ← (j.getObjValD TaxKernel.K.«eligibleMonths».name).getInt?.toOption
  let prior ← (j.getObjValD TaxKernel.K.«precedingPeriodMonths».name).getInt?.toOption
  let expense ← (j.getObjValD TaxKernel.K.«interestExpense».name).getInt?.toOption
  let share ← (j.getObjValD TaxKernel.K.«claimShare».name).getInt?.toOption
  let separate ← (j.getObjValD TaxKernel.K.«coupleSeparatePremaritalLoans».name).getBool?.toOption
  let rawHistory ← (j.getObjValD TaxKernel.K.«priorOtherLoanClaimMonths».name).getArr?.toOption
  let history ← rawHistory.toList.mapM (fun x => x.getInt?.toOption)
  let rawRent ← (j.getObjValD TaxKernel.K.«rentClaimMonths».name).getArr?.toOption
  let rent ← rawRent.toList.mapM (fun x => x.getInt?.toOption)
  if country != "CN" || !["commercialBank", "housingProvidentFund"].contains lender || rate != "firstHome" ||
      [borrower, owner, claimant].any (fun i => i < 0 || i >= Int.ofNat n) ||
      months < 0 || months > 12 || prior < 0 || expense < 0 || share != 100 ||
      history.length != n || history.any (fun x => x != 0) ||
      rent.length != n || rent.any (fun x => x != 0) ||
      (separate && (!c.married || claimant != owner || borrower != owner)) then none else
    some (claimant.toNat, if expense > 0 then 1000 * min months (pos (240 - prior)) else 0)

/-- 国发〔2018〕41号 arts14-15: legacy positive homeLoanInterest is the
caller-declared qualifying full-year claim of adult1 (1000 each month), not a
reduction of assessed pay. A substantive structured record takes precedence.
Sources/conditions: owners/CN/HOME_LOAN_DEDUP_REVIEW.md; both2025/2026. -/
def legacyHomeLoanClaim (c : HouseholdLine) : Bool :=
  let j := c.raw.getObjValD TaxKernel.K.«cnHomeLoanInterest».name
  TaxKernel.K.«homeLoanInterest».int c.raw > 0 &&
    (j == Lean.Json.null || j == Lean.Json.bool false || j == Lean.Json.str "" ||
     j == Lean.Json.arr #[] || j == Lean.Json.mkObj [] || j.getInt?.toOption == some 0)

def homeLoanDeduction (c : HouseholdLine) (i : Nat) : Int :=
  match homeLoanElection c with
  | some (who, amount) => if i == who then amount else 0
  | none => if i == 0 && legacyHomeLoanClaim c then 12 * 1000 else 0

def homeLoanWarnings (c : HouseholdLine) : List String :=
  if legacyHomeLoanClaim c then
    ["1100: legacy homeLoanInterest declares one qualifying full-year first-home loan claim for adult1;12000 additional deduction, assessed wages unchanged. Domestic home/legal lender/first-home rate, full-year eligibility within240months, sole full claimant, no prior-other-loan or spouse rental claim and evidence are caller facts; use cnHomeLoanInterest for explicit periods/election/history. Both input forms refer to one claim; substantive structured record takes precedence."]
  else if !homeLoanRequested c then [] else
  match homeLoanElection c with
  | none => ["1100 grade C: home-loan-interest record has missing/unsupported household, loan, full-claimant, period, prior-loan or rental-claim facts; no deduction from this record, including unsupported half-share or complex histories"]
  | some (who, amount) => [s!"1100 adult {who + 1}: home-loan-interest annual deduction {amount};1000 monthly within240-month same-loan period, explicit full annual claimant and no other-loan/rental claims; actual first-home rate, property, borrower, period/history/evidence supplied; dates,50%+50% elections and complex histories not reconstructed"]

/-- 国税函〔2009〕639号 III(1), (4): paid property tax on leased property is deducted before
the IIT Law art. 6(1)(4) / Implementing Regulations art. 14(2) statutory expense allowance
(800 yuan per monthly assessment when <= 4,000 yuan, or 20% when > 4,000 yuan), taxed at
20% under IIT Law art. 3(3). Preserves ordinary monthly calculation when `propTaxDue <= 0`.
Both 2025 and 2026. Sources/conditions: owners/CN/COMMERCIAL_RENT_IIT_DEDUCTION_REVIEW.md. -/
def rentalTaxWithPropDed (rent propTaxDue : Int) (housingRent10Pct : Bool := false) : Int :=
  -- 财税〔2008〕24号 II(1): "对个人出租住房取得的所得减按10％的税率征收个人所得税" (1000 bp).
  let rate := if housingRent10Pct then 1000 else flatRate
  if propTaxDue <= 0 then
    12 * divR .down (rate * rentTaxable (divR .down rent 12)) BP
  else
    let net := pos (rent - propTaxDue)
    let adjustedBase :=
      if net <= 0 then 0
      else if net <= 48000 then pos (net - 9600)
      else net - divR .down (2000 * net) BP
    divR .down (rate * adjustedBase) BP

/-- One person: (综合所得 tax, 经营所得 tax, 20 % taxes, comprehensive taxable income). `extra` = the person's
专项附加扣除 for the year; a person with no 综合所得 deducts it from 经营所得 (实施条例 art. 15: "应当减除费用6万元、专项扣除、
专项附加扣除以及依法确定的其他扣除"). -/
def person (sp : Special) (a : Adult) (div gains rent donations : Int) (extra : Int := 0) (deductionOverride : Option Int := none) (otherComp : Int := 0) (hasOtherComp : Bool := false) (businessPension : Int := 0) (businessDonations : Int := 0) (individualBusiness : Bool := false) (rentPropTaxDue : Int := 0) (housingRent10Pct : Bool := false) : Int × Int × Int × Int :=
  let comp := a.wages + otherComp
  let hasComp := comp > 0 || hasOtherComp
  let ti0 := pos (comp - basicDeduction - deductionOverride.getD (specialDeduction sp a.wages) - extra)
  let don := min donations (divR .down (donationPct * ti0) BP)
  let ti := pos (ti0 - don)
  let bizTI0 := if hasComp then pos a.selfEmployment else pos (a.selfEmployment - basicDeduction - extra)
  let bizBeforeDonation := pos (bizTI0 - businessPension)
  let bizDonation := min (pos businessDonations) (divR .down (donationPct * bizBeforeDonation) BP)
  let bizTI := bizBeforeDonation - bizDonation
  let rentTax := rentalTaxWithPropDed rent rentPropTaxDue housingRent10Pct
  let flat := divR .down (flatRate * (pos div + pos gains)) BP + rentTax
  -- 财政部 税务总局公告2023年第12号 I: "不超过200万元的部分，减半征收".
  -- National2023-2027; caller checks year and registered个体工商户 status, both2025/2026.
  -- Keep ordinary tax on the excess; whole-CNY convention matches Cover.soleCharges.
  -- Official source/hash and conditions: owners/CN/INDIVIDUAL_BUSINESS_RELIEF_REVIEW.md.
  let businessTax := taxOn schedBiz bizTI
  let businessRelief := if individualBusiness then (taxOn schedBiz (min bizTI 2000000) + 1) / 2 else 0
  (taxOn sched ti, businessTax - businessRelief, flat, ti)

/-- 财税〔2009〕167号 VIII: "从上市公司公开发行和转让市场取得的上市公司股票所得，继续免征个人所得税".
Untyped gains cannot establish asset/market/origin conditions; preserve ordinary
IIT Law arts3(3),6(1)(5) calculation and flag this scope, both2025/2026.
Official URL/version/hash/conditions: owners/CN/UNTYPED_GAIN_SCOPE_REVIEW.md. -/
def capitalGainsScopeWarnings (c : HouseholdLine) : List String :=
  if c.capitalGains > 0 && (c.year == 2025 || c.year == 2026) then
    ["1100 grade C: untyped capitalGains does not identify the asset, exchange or share origin. The amount uses ordinary property-transfer treatment; it does not establish the tax on qualifying unrestricted SSE/SZSE public-market shares, which are exempt under 财税〔2009〕167号 VIII. Use a separately classified disposal for those facts and exclude the same gain from the untyped aggregate. Private and restricted-share income rules remain separate (IIT Law arts3(3),6(1)(5))."]
  else []

/-- G-res, 2026 key (2025 figures unchanged). IIT Law (law/iit_law_2018_me1.txt) art. 6 (1) (1): "居民个人的综合所得，以每一纳税年度的
收入额减除费用六万元以及专项扣除、专项附加扣除和依法确定的其他扣除后的余额，为应纳税所得额"; (2): "非居民个人的工资、薪金所得，以每月收入额减除
费用五千元后的余额为应纳税所得额". An adult with `resident` (or `taxResident`) false takes only the 5,000 a month (60,000 a year;
for even monthly pay the monthly-converted table gives the annual table's tax), without 专项扣除 (employee social insurance and
housing fund), 专项附加扣除 or personal-pension deductions. Per-payment taxation of a non-resident's labour remuneration is
not modelled here. -/
def nonResident26 (c : HouseholdLine) (k : Nat) : Bool :=
  let a := (TaxKernel.K.«adults».arr c.raw).getD k Lean.Json.null
  c.year ≥ 2026 && k < c.adults.length && (!TaxKernel.K.«resident».bool a true || !TaxKernel.K.«taxResident».bool a true)

def out (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let sp := specialOf c
  let kids := childAnnual c
  /- 第六条 election per household: all to the first adult, all to the second, or 50 % each (a married couple); the
  household takes the allocation with the least total tax (ties: the first listed). `cnChildAlloc` (0 = first adult,
  1 = second, 2 = halves) fixes it instead. -/
  let alloc (k : Nat) (i : Nat) : Int :=
    if n = 1 then kids else if k = 2 then (if i = 0 then half1 kids else half2 kids) else if k = i then kids else 0
  let rentPropDue : Int := if n = 1 then pos ((c.int? "_cnNonHomeRentalPropTaxDue").getD 0) else 0
  let housingRent10Pct : Bool := n == 1 && TaxKernel.K.«_cnHousingRent10Pct».bool c.raw
  let run (k : Nat) := (c.adults.zip (List.range n)).map fun (a, i) =>
    person sp a (share c.dividends i) (share c.capitalGains i) (share c.rentalIncome i) (share c.charitable i) (if nonResident26 c i then 0 else (alloc k i + medicalSelfClaim ((TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null) + medicalFamilyDeduction c i + continuingDegreeDeduction ((TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null) + continuingCertificateDeduction c.year ((TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null) + elderSupportDeduction ((TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null) + homeLoanDeduction c i)) (some (if nonResident26 c i then 0 else (payrollContribution c sp a.wages true i + personalPensionComprehensive ((TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null)))) (otherComprehensive ((TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null)) (otherComprehensivePresent ((TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null)) (personalPensionBusiness ((TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null)) (netBusinessDonation ((TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null)) (c.year >= 2023 && c.year <= 2027 && (boolField ((TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null) "individualBusiness" || (n == 1 && TaxKernel.K.«individualBusiness».bool c.raw))) (rentPropTaxDue := rentPropDue) (housingRent10Pct := housingRent10Pct)
  let total (rs : List (Int × Int × Int × Int)) : Int := sumInts (rs.map fun r => r.1 + r.2.1 + r.2.2.1)
  let opts : List Nat := if n = 1 ∨ kids = 0 then [0] else if c.married then [0, 1, 2] else [0, 1]
  let rs := match c.int? "cnChildAlloc" with
    | some k => run k.toNat
    | none => (opts.map run).foldl (fun b r => if total r < total b then r else b) (run (opts.headD 0))
  let comp := sumInts (rs.map (·.1))
  let biz := sumInts (rs.map (·.2.1))
  let flat := sumInts (rs.map (·.2.2.1))
  Out.make c "CN" "CNY" (comp + biz + flat)
    (employeeSocial := sumInts (c.adults.zipIdx.map fun (a, i) => payrollContribution c sp a.wages false i))
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.2.2.2))), Out.d "comprehensiveTax" comp,
      Out.d "businessTax" biz, Out.d "flatRateTax" flat])
    (unsupported := [(if legacyHomeLoanClaim c || (homeLoanRequested c && (homeLoanElection c).isSome) then "专项附加扣除: existing child/medical/education/elderly claims and declared full home-loan-interest election considered; housing rent, half-share loan elections, parent education elections and multiple certificates not computed" else if (TaxKernel.K.«adults».arr c.raw).any (fun a => elderSupportRequested a && (elderSupportValue a).isSome) then "专项附加扣除: existing child/medical/education claims and declared own elderly support considered; housing, parent education elections and multiple certificates not computed" else if (TaxKernel.K.«adults».arr c.raw).any (fun a => continuingCertificateRequested a && (continuingCertificateValue c.year a).isSome) then "专项附加扣除: existing child/medical/degree claims and the declared own continuing-certificate award-year claim considered; elderly support, housing, parent education elections and multiple certificates not computed" else if (TaxKernel.K.«adults».arr c.raw).any (fun a => continuingDegreeRequested a && (continuingDegreeMonths a).isSome) then "专项附加扣除: existing child/medical claims and the declared continuing-degree self claim considered; elderly support, housing, parental education elections and certificate relief not computed" else if medicalFamilyRequested c && medicalFamilyReady c then "专项附加扣除: existing child claims and explicit patient-level medical elections applied; separate patient limits, no automatic medical election or carry-forward; elderly support, housing and continuing education not computed" else if (TaxKernel.K.«adults».arr c.raw).any (fun a => medicalSelfClaimAmount a > 0) then "专项附加扣除: existing child claims and each adult patient's declared medical self claim applied; elderly support, housing, continuing education, spouse medical transfers and child-patient medical claims not computed" else "专项附加扣除: children (education / infant care, 2,000 a month each) applied with the household's least-tax 第六条 allocation (inputs cnChildAlloc, cnChildDeduction); elderly support, housing, continuing education and serious illness not applied (no inputs)"),
      (if beijingEmployeePensionDefault c then
        "专项扣除 (IIT art6(1), Beijing decree183 art12): explicit CN-BJ ordinary covered full-year wages/annual employment bonus default to deductible employee pension8%, with2025/2026 half-year bounds; steady wages plus annual employment bonus proxy prior assessed pay. Explicit rate/bounds/assessment inputs take precedence. Other employee insurance and fund components need explicit inputs; retirement/status changes, contribution holidays and bonus-only housing-fund amounts are not reconstructed."
       else "专项扣除 (employee social insurance and housing fund, art. 6 (1)): outside the explicit Beijing pension default, calculated from cnSocialRate / cnHousingFundRate and supplied base bounds"),
      "interest ignored (deposit-interest tax under art. 18 suspended by the State Council; not read)",
      "unclassified dividends, rental receipts and gains use ordinary rates; separately classified assets and income records may receive specific treatment"] ++ capitalGainsScopeWarnings c ++ payrollPeriodWarnings c ++ fundAssessmentWarnings c ++ socialAssessmentWarnings c ++ otherComprehensiveWarnings c ++ personalPensionWarnings c ++ netBusinessDonationWarnings c ++ (if medicalFamilyRequested c && medicalFamilyReady c then (medicalSelfClaimWarnings c).map (fun line => line.replace "spouse transfers and child-patient claims not computed" "this self-claim input is patient-specific; separate valid family elections are considered") else medicalSelfClaimWarnings c) ++ medicalFamilyWarnings c ++ (if (TaxKernel.K.«adults».arr c.raw).any (fun a => continuingCertificateRequested a && (continuingCertificateValue c.year a).isSome) then (continuingDegreeWarnings c).map (fun line => line.replace "parental claims, multiple programmes and certificate relief not computed" "parental degree claims and multiple degree programmes not computed; separate certificate claim considered") else continuingDegreeWarnings c) ++ continuingCertificateWarnings c ++ elderSupportWarnings c ++ homeLoanWarnings c ++ ((TaxKernel.K.«adults».arr c.raw).toList.zipIdx.filterMap fun (a, i) =>
      if c.year >= 2023 && c.year <= 2027 && (TaxKernel.K.«individualBusiness».bool a || (n == 1 && TaxKernel.K.«individualBusiness».bool c.raw)) && TaxKernel.K.«selfEmployment».int a > 0 then
        some s!"1100 adult {i + 1}: individualBusiness identifies annual income wholly from registered个体工商户; MOF/STA2023No12 I halves tax on first2000000 taxable income; ordinary tax on excess retained. Mixed business legal forms, split annual records and other tax-credit interactions not computed."
      else none))

def country : Country := { code := "CN", name := "China (个人所得税, resident)", currency := "CNY", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- 速算扣除数 published with the monthly-converted table are not in the Act; the annual band sums at the thresholds: -/
/- W5 review: a single earner of 300,000 with two children: 300,000 - 60,000 - 48,000 = 192,000 taxable; tax
3 % x 36,000 + 10 % x 108,000 + 20 % x 48,000 = 1,080 + 10,800 + 9,600 = 21,480. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person {} { wages := 300000 } 0 0 0 0 48000).1 = 21480
#guard (person {} { wages := 300000 } 0 0 0 0).1 = 31080
#guard sched.ticks 36000 = 1080 * BP ∧ sched.ticks 144000 = 11880 * BP ∧ sched.ticks 960000 = 250080 * BP

/- PwC WWTS China, Individual - Deductions (22 July 2026): "A deduction equal to 20% of the gross receipt ...
   A further reduction of 30% is allowable for author's remuneration": 10,000 x 80 % + 10,000 x 80 % x 70 % = 13,600.
   Rental income: "exceeds CNY 4,000, a deduction equal to 20%"; "not more than CNY 4,000, a deduction of CNY 800";
   Taxes on personal income: "A flat rate of 20% is applied on ... rental income":
   120,000 / 12 = 10,000 x 80 % x 20 % = 1,600 x 12 = 19,200; 36,000 / 12 = 3,000 - 800 = 2,200 x 20 % = 440 x 12 = 5,280. -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: China, People's Republic of, 2026)
#guard otherComprehensive (Lean.Json.mkObj [("cnAuthorRemunerationGross", Lean.toJson (10000:Int)), ("cnLabourRemunerationGross", Lean.toJson (10000:Int))]) == 13600
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: China, People's Republic of, 2026)
#guard rentalTaxWithPropDed 120000 0 == 19200
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: China, People's Republic of, 2026)
#guard rentalTaxWithPropDed 36000 0 == 5280

end CnTax

-- B5 statute tests: begin (yuan; expected values by arithmetic from the anchored rule (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (个人所得税法 第六条第一款第四项: 财产租赁所得 "每次收入不超过四千元的，减除费用八百元；四千元以上的，减除百分之二十的费用", 实施条例 第十四条 (one month = 每次), via anchor anchor_CnTax_rentTaxable; 第三条第三项 20 %; 财税〔2008〕24号 II(1) 10 % for housing): annual rent 36 000 / 48 000 / 120 000 yuan, no property tax paid
#guard CnTax.rentalTaxWithPropDed 36000 0 == 5280
#guard CnTax.rentalTaxWithPropDed 36000 0 true == 2640
#guard CnTax.rentalTaxWithPropDed 48000 0 == 7680
#guard CnTax.rentalTaxWithPropDed 120000 0 == 19200
-- B5 statute tests: end
