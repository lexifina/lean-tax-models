import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Viet Nam: personal income tax of resident employees, 2025, and compulsory social insurance

Access tier B. The statute text is the National Assembly Office's consolidated Law on Personal Income Tax
(Văn bản hợp nhất số 103/VBHN-VPQH, 27/08/2025, Official Gazette (Công báo) No. 1283 + 1284 of 11-9-2025;
`vn/law/van-ban-hop-nhat-so-103-vbhn-vpqh-46034.pdf`, sha256 in SHA256SUMS; vbpl.vn answers 403 to scripts and the PIT
law is not in Global law). It consolidates Law 04/2007/QH12 as amended by Laws 26/2012/QH13 and 71/2014/QH13 (and
2024 land laws). Provisions used:
* art. 22 (2) "Biểu thuế lũy tiến từng phần": annual taxable income to 60 million 5 %; 60-120 10 %; 120-216 15 %;
  216-384 20 %; 384-624 25 %; 624-960 30 %; above 960 35 % (monthly: 5 / 10 / 18 / 32 / 52 / 80 million).
* art. 21 (1): taxable income from wages = taxable income less compulsory social, health and unemployment insurance
  contributions and the deductions of arts. 19-20.
* art. 19 (1) (as amended by Law 26/2012 art. 1 (4)): "Mức giảm trừ đối với đối tượng nộp thuế là 9 triệu đồng/tháng
  (108 triệu đồng/năm)"; "mỗi người phụ thuộc là 3,6 triệu đồng/tháng"; when the CPI moves by more than 20 % the
  Standing Committee adjusts these amounts "để áp dụng cho kỳ tính thuế tiếp theo". art. 19 (3) a): dependants include
  minor children; each dependant counted for one taxpayer only.
* art. 4 (7): bank deposit interest exempt; art. 4 (10): pensions paid by the Social Insurance Fund exempt;
  art. 23: dividends ("đầu tư vốn") 5 % flat.
* Law on Social Insurance 41/2024/QH15 art. 33 (1) a) (Global law, in force 2025-07-01): employee "8% tiền lương làm
  căn cứ đóng bảo hiểm xã hội bắt buộc"; art. 31 (1) đ): base capped at 20 x the reference amount.
Family deductions: Ministry of Finance, 17 October 2025, reporting the Standing Committee session and
Resolution 954/2020/UBTVQH14: the amounts in force from tax period 2020 are 11 million monthly for the taxpayer
and 4.4 million for each dependant. These apply in 2025; the new amounts begin with tax period 2026.
Official ministry article and public API capture: cover/HH1/VN/law/mof_october_2025.json.
The separately read consolidated PIT Law art. 19 provides the statutory adjustment mechanism.
W5: Nghị định 73/2024/NĐ-CP Điều 3 (2) sets lương cơ sở 2,340,000 from 1 July 2024; the SI monthly cap is 20 times
that amount. For January-June 2025, Law 58/2014/QH13 art. 89 (3) provides:
"cao hơn 20 lần mức lương cơ sở ... bằng 20 lần mức lương cơ sở".
Law 41/2024/QH15 art. 140 replaces Law 58 from 1 July 2025; its art. 31 (1) đ) supplies the later ceiling.
Held official Law 58 (20 November 2014), SHA256 5c0db537476fdd583203218f96e4807a4f83e1f807cf616be32823f09ddcada4:
https://congbaocdn.chinhphu.vn/CongBaoCP/VanBan/2014/11/15355/10505-1-201411631164-582014qh13pdf
Input vnSiBaseCapMonthly overrides the declared ceiling; w5Contrib false retains the earlier uncapped SI convention.
HH1 (2026-11-26): ordinary resident employees also pay BHYT 1.5 % and BHTN 1 %. Official Công báo PDFs read:
* Law 46/2014/QH13 art. 1 (7), amending Health Insurance Law art. 13 (1) (a): employer two thirds, employee one third;
  art. 1 (8), amending art. 14 (5): base cap 20 times lương cơ sở. Decree 146/2018/NĐ-CP art. 7 (1) (a): total 4.5 %.
* Decree 188/2025/NĐ-CP art. 6 (1) (a) keeps 4.5 % on the compulsory SI salary base and the same division.
* Law on Employment 38/2013/QH13 arts. 57 (1) (a), 58 (2): employee 1 %; private-sector base cap 20 times the
  regional minimum. Decree 74/2024/NĐ-CP art. 3 (1): region I monthly minimum 4,960,000. Region I is the declared
  default; vnUiBaseCapMonthly supplies other regions' caps. No employer contribution is added to employeeSocial.
* PIT Law, consolidated 103/VBHN-VPQH art. 21 (1): all three compulsory contributions deducted before PIT.
PDF URLs and SHA256 hashes are recorded in cover/HH1/VN/law; the 2026 model already has these insurance branches.
Unit: individual; dependants claimed by the higher earner.
-/

namespace VnTax
open TaxKernel

def sched : Schedule := Schedule.ofList [(0, 500), (60000000, 1000), (120000000, 1500), (216000000, 2000),
  (384000000, 2500), (624000000, 3000), (960000000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/- The monthly column is the annual column / 12. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [60000000, 120000000, 216000000, 384000000, 624000000, 960000000].all fun t => t % 12 = 0

def selfDeduction : Int := 132000000
def dependantDeduction : Int := 12 * 4400000
def siRate : Int := 800
def hiRate : Int := 150
def uiRate : Int := 100
def uiCapRegionI : Int := 20 * 4960000
def dividendRate : Int := 500

def si (wages : Int) : Int := divR .down (siRate * pos wages) BP

/-- PIT Law art. 19 and Resolution 954/2020/UBTVQH14: 2025 monthly deductions 11 / 4.4 million,
confirmed by the Ministry of Finance on 17 October 2025. Explicit monthly inputs remain available.
Law 41/2024 art. 31 (1) đ) caps the social-insurance base at 20 times the reference amount. -/
structure Params where
  selfMonthly : Int := 11000000
  depMonthly : Int := 4400000
  siCapMonthly : Option Int := none
  uiCapMonthly : Int := uiCapRegionI

def siWith (p : Params) (wages : Int) : Int :=
  match p.siCapMonthly with
  | some cap => perPeriod 12 (fun m => divR .down (siRate * min (pos m) cap) BP) wages
  | none => si wages

/-- Employee health insurance: the same capped base as compulsory SI. -/
def hiWith (p : Params) (wages : Int) : Int :=
  match p.siCapMonthly with
  | some cap => perPeriod 12 (fun m => divR .down (hiRate * min (pos m) cap) BP) wages
  | none => divR .down (hiRate * pos wages) BP

/-- Private-sector employee unemployment insurance, capped by workplace region. -/
def uiWith (p : Params) (wages : Int) : Int :=
  perPeriod 12 (fun m => divR .down (uiRate * min (pos m) p.uiCapMonthly) BP) wages

def insWith (p : Params) (wages : Int) : Int := siWith p wages + hiWith p wages + uiWith p wages

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard insWith { siCapMonthly := some 46800000 } 240000000 = 25200000
#guard hiWith { siCapMonthly := some 46800000 } 1500000000 = 8424000
#guard uiWith {} 1500000000 = 11904000
#guard insWith { siCapMonthly := some 46800000 } 1200000000 = 65256000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard siWith {} 120000000 = 9600000
#guard siWith { siCapMonthly := some 46800000 } 1200000000 = 12 * 3744000

/-- W5 pattern A: Nghị định 73/2024/NĐ-CP Điều 3 (2): mức lương cơ sở from 1 July 2024. -/
def luongCoSo : Int := 2340000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard siWith { siCapMonthly := some (20 * luongCoSo) } 1200000000 = 12 * 3744000

/-- Consolidated PIT Law103/2025 art21(1): deduct contributions borne on the insured cash wage.
Law41/2024 art31(1)(b) defines contractual regular pay. A separate employer-paid
third-party housing benefit is added only to PIT income, retaining this wage base. -/
def contributoryWages (c : HouseholdLine) (i : Nat) (w : Int) : Int :=
  let adults := (c.raw.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]
  let a := (adults[i]?).getD Lean.Json.null
  let base := (a.getObjValAs? Int "vnContributoryWages").toOption.getD w
  if 0 ≤ base && base ≤ w then base else w

/-- Vietnamese Social Insurance Fund old-age pension in payment for all twelve months.
`out` treats `a.pension` as an exempt Social Insurance Fund pension (PIT Law 103/VBHN-VPQH
art. 4(10); Law 109/2025 art. 4(9)), so a positive `pension` identifies a pensioner unless
`vnSifOldAgePensionAllYear` explicitly overrides it.
Compulsory SI exclusion: Law 58/2014/QH13 art. 123(9) ("Người hưởng lương hưu, trợ cấp bảo
hiểm xã hội, trợ cấp hàng tháng mà đang giao kết hợp đồng lao động thì không thuộc đối tượng
tham gia bảo hiểm xã hội bắt buộc", Jan-Jun 2025); Law 41/2024/QH15 art. 2(7)(a) (from 1 Jul 2025).
UI exclusion: Employment Law 38/2013/QH13 art. 43(2) ("đang hưởng lương hưu ... thì không phải
tham gia bảo hiểm thất nghiệp", 2025); Employment Law 74/2025/QH15 art. 31(2) (from 1 Jan 2026). -/
def statutoryOldAgePensionAllYear (c : HouseholdLine) (i : Nat) : Bool :=
  let adults := (c.raw.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]
  let a := (adults[i]?).getD Lean.Json.null
  (c.year == 2025 || c.year == 2026) &&
    match (a.getObjValAs? Bool "vnSifOldAgePensionAllYear").toOption with
    | some b => b
    | none => match c.adults[i]? with | some ad => decide (ad.pension > 0) | none => false

def siForAdult (c : HouseholdLine) (i : Nat) (p : Params) (w : Int) : Int :=
  if VnTax.statutoryOldAgePensionAllYear c i then 0 else siWith p w

def uiForAdult (c : HouseholdLine) (i : Nat) (p : Params) (w : Int) : Int :=
  if VnTax.statutoryOldAgePensionAllYear c i then 0 else uiWith p w

/-- Health Law46/2014 art1(6)-(7), arts12(1)(a),13(2): ordinary employee
coverage has priority through June 2025. Law51/2024 art1(11), art13(5)(d),
effective 1 July 2025 under art3(1): "tham gia theo đối tượng do cơ quan bảo hiểm xã hội đóng".
The existing twelve-month wage allocation gives integer remainder units to the first months. -/
def firstHalfWages (w : Int) : Int :=
  let w := pos w
  6 * (w / 12) + min (w % 12) 6

def hiForAdult (c : HouseholdLine) (i : Nat) (p : Params) (w : Int) : Int :=
  if VnTax.statutoryOldAgePensionAllYear c i then
    let firstHalf := firstHalfWages w
    match p.siCapMonthly with
    | some cap => perPeriod 6 (fun m => divR .down (hiRate * min (pos m) cap) BP) firstHalf
    | none => perPeriod 6 (fun m => divR .down (hiRate * pos m) BP) firstHalf
  else hiWith p w

-- PIT Law103 art21(1), Law109 art8(2): deduct contributions assessed
-- in the declared participation profile; Fund-paid coverage is not a payroll deduction.
def insForAdult (c : HouseholdLine) (i : Nat) (p : Params) (w : Int) : Int :=
  siForAdult c i p w + hiForAdult c i p w + uiForAdult c i p w

def out (c : HouseholdLine) : Out :=
  let idx := List.range c.adults.length
  let n : Int := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let top : Nat := match c.adults with
    | [a0, a1] => if a1.wages > a0.wages then 1 else 0
    | _ => 0
  let p : Params := { selfMonthly := (c.int? "vnSelfDeductionMonthly").getD 11000000,
                      depMonthly := (c.int? "vnDependantDeductionMonthly").getD 4400000,
                      siCapMonthly := match c.int? "vnSiBaseCapMonthly" with
                        | some x => some x
                        | none => if (c.bool? "w5Contrib").getD true then some (20 * luongCoSo) else none,
                      uiCapMonthly := (c.int? "vnUiBaseCapMonthly").getD uiCapRegionI }
  let rs := (c.adults.zip idx).map fun (a, i) =>
    let deps : Int := if i = top then (c.childrenUnder 18 : Nat) else 0
    -- 2 Dec 2026: Luật Thuế thu nhập cá nhân 109/2025/QH15 Điều 11 khoản 1 (before 2026:
    -- Luật 04/2007/QH12 Điều 20): contributions to charity, humanitarian and study-promotion funds are deducted
    -- from the income before tax; the household's `charitable` is taken by the adult with the dependants (`top`).
    let ti := pos (pos a.wages - insForAdult c i p (contributoryWages c i a.wages) - 12 * p.selfMonthly - 12 * p.depMonthly * deps
      - (if i = top then pos c.charitable else 0))
    (sched.tax Rule.unitDown ti, ti)
  let divTax := sumInts (idx.map fun i => divR .down (dividendRate * pos (share c.dividends i)) BP)
  Out.make c "VN" "VND" (sumInts (rs.map (·.1))) (surtaxes := [("dividendTax", divTax)])
    (employeeSocial := sumInts ((c.adults.zip idx).map fun (a, i) => insForAdult c i p (contributoryWages c i a.wages)))
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.2))),
      Out.d "socialInsurance" (sumInts ((c.adults.zip idx).map fun (a, i) => siForAdult c i p (contributoryWages c i a.wages))),
      Out.d "healthInsurance" (sumInts ((c.adults.zip idx).map fun (a, i) => hiForAdult c i p (contributoryWages c i a.wages))),
      Out.d "unemploymentInsurance" (sumInts ((c.adults.zip idx).map fun (a, i) => uiForAdult c i p (contributoryWages c i a.wages))),
      Out.dStr "note" "bank interest and Social-Insurance-Fund pensions exempt (art. 4 (7), (10)); ordinary insured-wage SI ceiling: Law58/2014 art89(3) January-June2025, Law41/2024 art31(1)(đ) July-December2025,20 times the basic/reference amount"] ++ (if idx.any (fun i => VnTax.statutoryOldAgePensionAllYear c i) then
        [Out.dStr "pensionContributionScope" "Declared full-year Social Insurance Fund old-age pension excludes SI and UI participation for the declared adult; ordinary payroll HI is assessed for January-June2025 only. From1July2025 Health Insurance Law art13(5)(d) gives Fund coverage priority; labour-law cash compensation is not imputed"] else []))
    (unsupported := (if (c.adults.zip idx).any (fun ai => ai.1.wages > 0 && !(VnTax.statutoryOldAgePensionAllYear c ai.2)) then [(if (c.int? "vnUiBaseCapMonthly").isSome then "unemployment insurance uses the declared monthly base ceiling; wages assumed fully insurable and spread over 12 months" else "unemployment insurance base uses region I cap 99.2 million monthly; other workplace regions and public-sector employees need vnUiBaseCapMonthly; wages assumed fully insurable and spread over 12 months")] else []) ++
      (if c.adults.any (fun a => a.selfEmployment ≠ 0) then ["business income of individuals: presumptive (turnover-based) regime not modelled"] else []) ++
      (if c.rentalIncome ≠ 0 then ["rent: turnover-based tax not modelled"] else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains: 0.1 % of proceeds (securities) / 2 % (real estate) need the price"] else []))

def country : Country := { code := "VN", name := "Viet Nam", currency := "VND", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

-- Pensioner with wages in 2025: SI=0, UI=0, HI=506,250 (Jan-Jun 2025 only)
private def pensioner25 : HouseholdLine :=
  { id := "t25", year := 2025, adults := [{ age := 40, wages := 67500000, pension := 202500000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard statutoryOldAgePensionAllYear pensioner25 0 == true
#guard (out pensioner25).employeeSocial == 506250

end VnTax
