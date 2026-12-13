import TaxKernel.World
import VnTax.Basic
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `VnTax/Basic.lean` by y2026/tools/pit_copy.py (namespace VnTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Viet Nam: resident employee income and compulsory employee insurance, tax period 2026

p26; official original-language sources read26November2026.
Law109/2025/QH15 arts8(2),9,10,29(2), signed10December2025 (Gazette37,22January2026):
"Các quy định liên quan đến thu nhập ... từ tiền lương, tiền công của cá nhân cư trú áp dụng từ kỳ tính thuế năm2026".
Annual taxable-income table (millionVND / percent): "Đến120 ...5; Trên120 đến360 ...10;
Trên360 đến720 ...20; Trên720 đến1.200 ...30; Trên1.200 ...35".
Art10(1): "Mức giảm trừ đối với người nộp thuế là15,5 triệu đồng/tháng (186 triệu đồng/năm)";
"Mức giảm trừ đối với mỗi người phụ thuộc là6,2 triệu đồng/tháng".
Art8(2) deducts compulsory "bảo hiểm xã hội, bảo hiểm y tế, bảo hiểm thất nghiệp" before PIT.
Law41/2024/QH15 arts31(1)(đ),33(1)(a),141(13): employee "8% tiền lương làm căn cứ đóng";
maximum "20 lần mức tham chiếu"; "Khi chưa bãi bỏ mức lương cơ sở thì mức tham chiếu ... bằng mức lương cơ sở".
Decree73/2024 art3(2): "Từ ngày01 tháng7 năm2024 ...2.340.000 đồng/tháng".
Decree161/2026 arts3(2),6: "Từ ngày01 tháng7 năm2026 ...2.530.000 đồng/tháng";
73/2024 ceases then. Thus SI/HI monthly bases46.8m January-June and50.6m July-December2026.
Decree188/2025 art6(1)(a): "4,5% ... người sử dụng lao động đóng hai phần ba và người lao động đóng một phần ba";
employee HI1.5%, applicable from1July2025 under art70(2).
Decree374/2025 arts4(1),45: "Người lao động đóng bằng1% tiền lương tháng", from1January2026.
Law74/2025 art34(2): UI maximum "20 lần mức lương tối thiểu tháng theo vùng".
Decree293/2025 arts3,5, from1January2026: "VùngI5.310.000"; default UI base106.2m/month.
Workplace region is a sub-national classification: RegionI jurisdictions listed in that decree's Annex;
regionsII-IV require vnUiBaseCapMonthly (94.6m/82.8m/74m). Explicit SI cap overrides both half-years;
w5Contrib false retains the earlier calculation convention. Uniform fully insurable monthly wages and
ordinary compulsory-insurance employee eligibility are input conventions. Minor children are modelled;
other eligible dependants, qualification changes during the year and employment interruptions are not.
Original PDF URLs, dates, SHA256 hashes and operative quotations: audit/PARITY_FIXES/VN_LAW_READ_RESUMED.json.
The 2025 layer is separate and unchanged. Investment-income exemptions/rates are outside this review.
-/

namespace VnTax26
open TaxKernel

-- Law109/2025/QH15 arts9,29(2): official 2026 annual tariff; original table and source hash above.
def sched : Schedule := Schedule.ofList [(0, 500), (120000000, 1000), (360000000, 2000), (720000000, 3000), (1200000000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/- The monthly column is the annual column / 12. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [120000000, 360000000, 720000000, 1200000000].all fun t => t % 12 = 0

-- Law109/2025/QH15 art10(1)(a): "15,5 triệu đồng/tháng (186 triệu đồng/năm)", tax period2026.
def selfDeduction : Int := 12 * 15500000
-- Law109/2025/QH15 art10(1)(b): "6,2 triệu đồng/tháng", tax period2026.
def dependantDeduction : Int := 12 * 6200000
def siRate : Int := 800
-- Y2026: BHYT employee 1.5 %: Nghị định 188/2025/NĐ-CP Điều 6 khoản 1 a) (4.5 % of the BHXH wage base, one third by the employee)
def hiRate : Int := 150
-- Y2026: BHTN employee 1 %: Luật Việc làm 74/2025/QH15 Điều 33 khoản 1 a), Nghị định 374/2025/NĐ-CP Điều 4 khoản 1 (from 1.1.2026)
def uiRate : Int := 100
-- Y2026: BHTN base cap 20 x the region I minimum wage 5,310,000 from 1.1.2026 (Luật 74/2025 Điều 34 khoản 2; Nghị định 293/2025)
def uiCapRegionI : Int := 20 * 5310000
def dividendRate : Int := 500

def si (wages : Int) : Int := divR .down (siRate * pos wages) BP

/-- Explicit monthly deduction/cap inputs override the statutory2026 defaults in out.
Law109/2025 art10; Law41/2024 arts31,141; Decree161/2026 art3(2). -/
structure Params where
  selfMonthly : Int := 9000000
  depMonthly : Int := 3600000
  siCapMonthly : Option Int := none
  -- Y2026: cap from 1 July 2026 (lương cơ sở 2,530,000); none = one cap all year
  siCapMonthly2 : Option Int := none
  -- Y2026: BHTN monthly base cap (none = uncapped)
  uiCapMonthly : Option Int := none

def siWith (p : Params) (wages : Int) : Int :=
  match p.siCapMonthly with
  | some cap =>
    -- Y2026: two half-years when a second cap is set
    match p.siCapMonthly2 with
    | some cap2 => perPeriod 6 (fun m => divR .down (siRate * min (pos m) cap) BP) (half1 wages)
        + perPeriod 6 (fun m => divR .down (siRate * min (pos m) cap2) BP) (half2 wages)
    | none => perPeriod 12 (fun m => divR .down (siRate * min (pos m) cap) BP) wages
  | none => si wages

-- Y2026: the BHXH base (caps by half-year) at another rate: BHYT follows the BHXH wage base
def siWithR (r : Int) (p : Params) (wages : Int) : Int :=
  match p.siCapMonthly with
  | some cap =>
    match p.siCapMonthly2 with
    | some cap2 => perPeriod 6 (fun m => divR .down (r * min (pos m) cap) BP) (half1 wages)
        + perPeriod 6 (fun m => divR .down (r * min (pos m) cap2) BP) (half2 wages)
    | none => perPeriod 12 (fun m => divR .down (r * min (pos m) cap) BP) wages
  | none => divR .down (r * pos wages) BP
-- Y2026: BHYT and BHTN of one employee
def hiWith (p : Params) (wages : Int) : Int := siWithR hiRate p wages
def uiWith (p : Params) (wages : Int) : Int :=
  match p.uiCapMonthly with
  | some cap => perPeriod 12 (fun m => divR .down (uiRate * min (pos m) cap) BP) wages
  | none => divR .down (uiRate * pos wages) BP
-- Y2026: compulsory employee insurance deducted before PIT (Luật 109/2025/QH15 Điều 8 khoản 2)
def insWith (p : Params) (wages : Int) : Int := siWith p wages + hiWith p wages + uiWith p wages
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard siWithR siRate { siCapMonthly := some 46800000, siCapMonthly2 := some 50600000 } 1200000000 = siWith { siCapMonthly := some 46800000, siCapMonthly2 := some 50600000 } 1200000000
#guard siWith {} 120000000 = 9600000
#guard siWith { siCapMonthly := some 46800000 } 1200000000 = 12 * 3744000

/-- W5 pattern A: Nghị định 73/2024/NĐ-CP Điều 3 (2): mức lương cơ sở from 1 July 2024. -/
def luongCoSo : Int := 2340000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard siWith { siCapMonthly := some (20 * luongCoSo) } 1200000000 = 12 * 3744000

/-- PIT Law109/2025 art8(2): deduct contributions borne on the insured cash wage.
Law41/2024 art31(1)(b) defines contractual regular pay. A separate employer-paid
third-party housing benefit is added only to PIT income, retaining this wage base. -/
def contributoryWages (c : HouseholdLine) (i : Nat) (w : Int) : Int :=
  let adults := (c.raw.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]
  let a := (adults[i]?).getD Lean.Json.null
  let base := (a.getObjValAs? Int "vnContributoryWages").toOption.getD w
  if 0 ≤ base && base ≤ w then base else w

def siForAdult (c : HouseholdLine) (i : Nat) (p : Params) (w : Int) : Int :=
  if VnTax.statutoryOldAgePensionAllYear c i then 0 else siWith p w

def uiForAdult (c : HouseholdLine) (i : Nat) (p : Params) (w : Int) : Int :=
  if VnTax.statutoryOldAgePensionAllYear c i then 0 else uiWith p w

/-- Law51/2024 art1(11), Health Insurance Law art13(5)(d), effective
1 July 2025 under art3(1): "tham gia theo đối tượng do cơ quan bảo hiểm xã hội đóng".
The declared full-year old-age pension gives Fund coverage priority throughout 2026. -/
def hiForAdult (c : HouseholdLine) (i : Nat) (p : Params) (w : Int) : Int :=
  if VnTax.statutoryOldAgePensionAllYear c i then 0 else hiWith p w

-- PIT Law109 art8(2): only contributions assessed in this participation
-- profile are deductible; Fund-paid coverage is not a payroll deduction.
def insForAdult (c : HouseholdLine) (i : Nat) (p : Params) (w : Int) : Int :=
  siForAdult c i p w + hiForAdult c i p w + uiForAdult c i p w

def out (c : HouseholdLine) : Out :=
  let idx := List.range c.adults.length
  let n : Int := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let top : Nat := match c.adults with
    | [a0, a1] => if a1.wages > a0.wages then 1 else 0
    | _ => 0
  -- Y2026: Law 109/2025/QH15 art. 10: 15.5 m / 6.2 m a month; SI cap 20 x 2,530,000 from 1 July 2026
  let p : Params := { selfMonthly := (c.int? "vnSelfDeductionMonthly").getD 15500000,
                      depMonthly := (c.int? "vnDependantDeductionMonthly").getD 6200000,
                      siCapMonthly2 := (if (c.int? "vnSiBaseCapMonthly").isSome then none else if (c.bool? "w5Contrib").getD true then some (20 * 2530000) else none),
                      siCapMonthly := match c.int? "vnSiBaseCapMonthly" with
                        | some x => some x
                        | none => if (c.bool? "w5Contrib").getD true then some (20 * luongCoSo) else none,
                      -- Y2026: BHTN cap, region I unless vnUiBaseCapMonthly is given
                      uiCapMonthly := match c.int? "vnUiBaseCapMonthly" with
                        | some x => some x
                        | none => if (c.bool? "w5Contrib").getD true then some uiCapRegionI else none }
  let rs := (c.adults.zip idx).map fun (a, i) =>
    let deps : Int := if i = top then (c.childrenUnder 18 : Nat) else 0
    -- Y2026: BHXH + BHYT + BHTN deducted
    -- 2 Dec 2026: Luật Thuế thu nhập cá nhân 109/2025/QH15 Điều 11 khoản 1 (before 2026:
    -- Luật 04/2007/QH12 Điều 20): contributions to charity, humanitarian and study-promotion funds are deducted
    -- from the income before tax; the household's `charitable` is taken by the adult with the dependants (`top`).
    let ti := pos (pos a.wages - insForAdult c i p (contributoryWages c i a.wages) - 12 * p.selfMonthly - 12 * p.depMonthly * deps
      - (if i = top then pos c.charitable else 0)
      -- 2 Dec 2026: Luật 109/2025/QH15 Điều 8 khoản 2 with Nghị định 253/2026/NĐ-CP (Công báo
      -- 402, 16-07-2026; applies from tax period 2026): supplementary pension insurance, voluntary pension and life
      -- insurance contributions are deducted "tổng tối đa không quá 03 triệu đồng/tháng" (36 m a year).
      - (if i = top then min (pos c.pensionContributions) 36000000 else 0))
    (sched.tax Rule.unitDown ti, ti)
  let divTax := sumInts (idx.map fun i => divR .down (dividendRate * pos (share c.dividends i)) BP)
  Out.make c "VN" "VND" (sumInts (rs.map (·.1))) (surtaxes := [("dividendTax", divTax)])
    (employeeSocial := sumInts ((c.adults.zip idx).map fun (a, i) => insForAdult c i p (contributoryWages c i a.wages)))
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.2))),
      Out.d "socialInsurance" (sumInts ((c.adults.zip idx).map fun (a, i) => siForAdult c i p (contributoryWages c i a.wages))),
      Out.d "healthInsurance" (sumInts ((c.adults.zip idx).map fun (a, i) => hiForAdult c i p (contributoryWages c i a.wages))),
      Out.d "unemploymentInsurance" (sumInts ((c.adults.zip idx).map fun (a, i) => uiForAdult c i p (contributoryWages c i a.wages))),
      Out.dStr "note" "bank interest and Social-Insurance-Fund pensions exempt (art. 4 (7), (10)); 2026: official Law109/2025 arts9/10/29(2), five-band tariff and deductions15.5/6.2 million a month; ordinary eligible employees deduct BHXH 8 % + BHYT 1.5 % + BHTN 1 % (Nghị định 188/2025 Điều 6, Nghị định 374/2025 Điều 4); SI ceiling Law41/2024 art31(1)(đ),20 times the reference amount with dated reference-amount periods; investment-income rates not re-read"] ++ (if idx.any (fun i => VnTax.statutoryOldAgePensionAllYear c i) then
        [Out.dStr "pensionContributionScope" "Declared full-year Social Insurance Fund old-age pension excludes SI, UI and HI payroll contributions for the declared adult; Health Insurance Law art13(5)(d) gives Fund coverage priority throughout2026; labour-law cash compensation is not imputed"] else []))
    (unsupported := (if (c.adults.zip idx).any (fun ai => ai.1.wages > 0 && !(VnTax.statutoryOldAgePensionAllYear c ai.2)) then ["Resident ordinary employees: official2026 deductions15.5/6.2 million monthly; minor children only. Other qualifying dependants and part-year eligibility need separate facts; wages assumed fully insurable and spread evenly over12months",
        (if (c.int? "vnUiBaseCapMonthly").isSome then "unemployment insurance (BHTN) uses the declared monthly base ceiling; workplace region and applicable pay regime determine that ceiling" else "unemployment insurance (BHTN) base capped at 20 x the region I minimum wage (106.2 m a month from 1.1.2026); regions II-IV have lower caps: give vnUiBaseCapMonthly")] else []) ++
      (if c.adults.any (fun a => a.selfEmployment ≠ 0) then ["business income of individuals: presumptive (turnover-based) regime not modelled"] else []) ++
      (if c.rentalIncome ≠ 0 then ["rent: turnover-based tax not modelled"] else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains: 0.1 % of proceeds (securities) / 2 % (real estate) need the price"] else []))

def country : Country := { code := "VN", name := "Viet Nam", currency := "VND", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

end VnTax26
