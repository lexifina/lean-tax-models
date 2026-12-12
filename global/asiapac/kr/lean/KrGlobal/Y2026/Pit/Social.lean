import KrGlobal.Y2026.Pit.Basic

-- Copied from the vendored 1.x `KrTax/Social.lean` by y2026/tools/pit_copy.py (namespace KrTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Employee social insurance, 2025 (사업장가입자 / 직장가입자, employee share)

Annual amounts from annual wages at the statutory rates (the OECD's convention); simplifications, stated:
* 국민연금 (NPA §88③: 4.5 %) on the 기준소득월액 = monthly wage cut to the 1,000 won (국민연금법 시행령 §5①)
  within the floor and ceiling of each July–June period (2025: 6 months of each). Members aged 60+ do not
  contribute (국민연금법 §8: 18세 이상 60세 미만). Not modelled: mid-year revaluation, 10-won truncation of monthly bills.
* 건강보험 3.545 % (half of 7.09 %, NHID §44①), 장기요양 0.4591 % (half of 0.9182 %, LTCD §4), 고용보험 0.9 % (half of
  1.8 %, EIPD §12①2). Not modelled: the health premium's upper limit (보수월액보험료 상한, binding only above about
  127 million won a month), monthly 10-won truncation.
* 지역가입자 (self-employed, no wages): 국민연금 9 % (NPA §88④) of business income within the ceilings; 건강보험 7.09 %
  + 장기요양 0.9182 % of business income (the property part of the 지역 premium is not modelled).
-/

namespace KrTax26
open TaxKernel

/-- 기준소득월액 for one period: the monthly wage cut to the 1,000 won, within `[lo, hi]`. -/
def pensionBase (lo hi monthly : Int) : Int := clamp lo hi (floorTo 1000 monthly)

/-- Employee 국민연금 for the year: six months at each period's base. -/
def pensionEmployee (age : Nat) (wages : Int) (y : Int := 2025) : Int :=
  -- NPA8(2), dated 2025/2026: "18세 미만 근로자는 사업장가입자가 되는 것으로 본다".
  -- Ordinary insured workplace profile; "본인이 원하지 아니하면" opt-out and special membership are not represented.
  -- Sources/versions/hashes and all conditions: owners/KR/NPS_UNDER18_LAW16.md. Regional age18 remains in pensionSelf.
  if wages ≤ 0 ∨ age ≥ 60 ∨ (age < 18 ∧ y ≠ 2025 ∧ y ≠ 2026) then 0
  else
    let m := wages / 12
    let ((f1, c1), (f2, c2)) := pensionLimitsY y
    -- Y2026: 국민연금법 부칙 제4조①1: 9.5 % in 2026 (employee half 4.75 %)
    if y = 2026 then 6 * mulDiv (pensionBase f1 c1 m) 475 10000 + 6 * mulDiv (pensionBase f2 c2 m) 475 10000
    else
    6 * mulDiv (pensionBase f1 c1 m) pensionRatePermille 1000
      + 6 * mulDiv (pensionBase f2 c2 m) pensionRatePermille 1000

/-- 2025 월별 보험료액 상한 (국민건강보험법 §69⑥, 시행령 §32, 보건복지부고시 제2024-289호 제2조 제1호·제2호, 2024.12.30 개정, 2025.01.01 시행;
    "1. 직장가입자의 보수월액보험료 : 9,008,340원" [근로자 부담 4,504,170원/월 = 연 54,050,040원],
    "2. 직장가입자의 소득월액 보험료 및 지역가입자의 월별 보험료액 : 4,504,170원" [연 54,050,040원];
    held `owners/KR/sources/nhis_health_limit_body2025_26.response.gz`,
    sha256 `ab49085eb99c85c04e31187e2cf2206d8f243041a0fa4882982cb8f9492c0a28`). -/
def healthCapAnnual2025 : Int := 12 * 4504170

/-- Y2026: 2026 월별 보험료액 상한 (국민건강보험법 §69⑥, 시행령 §32, 보건복지부고시 제2025-222호 제2조 제1호·제2호, 2025.12.24 개정, 2026.01.01 시행;
    "1. 직장가입자의 보수월액보험료 : 9,183,480원" [근로자 부담 4,591,740원/월 = 연 55,100,880원],
    "2. 직장가입자의 소득월액 보험료 및 지역가입자의 월별 보험료액 : 4,591,740원" [연 55,100,880원];
    held `owners/KR/sources/nhis_health_limit_body2026_26.response.gz`,
    sha256 `ef5bec4478001d41fb25dbed3948d398a194f7e01fe7c4f4bf8acff0be679a5c`). -/
def healthCapAnnual2026 : Int := 12 * 4591740

/-- 2025 employee 건강보험료 (국민건강보험법 §69④·⑥, 시행령 §32·§44①, 보건복지부고시 제2024-289호 제2조 제1호). -/
def healthEmployee (wages : Int) : Int := min (mulDiv (pos wages) healthRateTotal 20000) healthCapAnnual2025
/-- 2025 employee 장기요양보험료 (노인장기요양보험법 §9①, 시행령 §4: 건강보험료 × 0.9182% / 7.09%). -/
def ltcEmployee (wages : Int) : Int := mulDiv (healthEmployee wages) ltcRatePpm (healthRateTotal * 100)
def employmentEmployee (wages : Int) : Int := mulDiv (pos wages) empRatePermille 2000

/-- Tax years 2022–2023 (tests round 5). 국민건강보험법 시행령 §44①: "1만분의 699" in the version in force from
2022-01-01 (대통령령 제32190호, `refs/lawgo/국민건강보험법시행령_32190_ef20220101.txt`) and "1만분의 709" from 2023-01-01
(제33128호; also the display of 제32293호). 노인장기요양보험법 시행령 §4: 2022 "장기요양보험료율은 1만분의 1,227" — then a
rate on the 건강보험료 (제32236호, efYd 2022-01-01) — and 2023 "100만분의 9,082" of the 보수 (제33100호, efYd 2023-01-01). 고용보험료
징수법 시행령 §12①2 "1천분의 18" from 2022-07-01 (대통령령 제32302호 부칙 제1조 단서, "2022년 7월 1일부터 시행"); "1천분의 16"
before: the same decree (제32302호, 2021. 12. 31.) as in force on 2022-01-01 (lsiSeq 238669, efYd 20220101, round 8;
`refs/lawgo/고용보험_및_산업재해보상보험의_보험료징수_등에_관한_법률_시행령_32302.txt`): §12①2 "실업급여의 보험료율: 1천분의
16"; 부칙 제2조 applies the new rate from the monthly premium of July 2022. -/
def healthEmployeeY (y : Int) (wages : Int) : Int :=
  -- Y2026: 국민건강보험법 §69⑥, 시행령 제32조·제44조①, 보건복지부고시 제2025-222호 제2조 제1호: 7.19 % (employee half 3.595 %, 연 상한 55,100,880원)
  if y = 2026 then min (mulDiv (pos wages) 719 20000) healthCapAnnual2026 else
  if y = 2022 then mulDiv (pos wages) 699 20000 else
  if y = 2025 then healthEmployee wages else mulDiv (pos wages) healthRateTotal 20000
def ltcEmployeeY (y : Int) (wages : Int) : Int :=
  -- Y2026: 노인장기요양보험법 §9①, 시행령 제4조: 건강보험료 × 0.9448 % / 7.19 %
  if y = 2026 then mulDiv (healthEmployeeY 2026 wages) 9448 71900 else
  if y = 2022 then mulDiv (healthEmployeeY 2022 wages) 1227 10000 else if y = 2023 then mulDiv (pos wages) 9082 2000000 else
  if y = 2025 then ltcEmployee wages else mulDiv (pos wages) ltcRatePpm 2000000
def employmentEmployeeY (y : Int) (wages : Int) : Int :=
  if y = 2022 then mulDiv (pos wages) 16 4000 + mulDiv (pos wages) 18 4000 else employmentEmployee wages

/-- Self-employed (지역가입자) 국민연금: 9 % of business income within the year's ceilings. -/
def pensionSelf (age : Nat) (biz : Int) : Int :=
  if biz ≤ 0 ∨ age ≥ 60 ∨ age < 18 then 0
  else
    let m := biz / 12
    6 * mulDiv (pensionBase pensionFloorH1 pensionCeilH1 m) (2 * pensionRatePermille) 1000
      + 6 * mulDiv (pensionBase pensionFloorH2 pensionCeilH2 m) (2 * pensionRatePermille) 1000

/-- 2025 지역가입자 월별 보험료액 하한 (국민건강보험법 §69⑥, 시행령 §32, 시행규칙 §44③ 단서, 보건복지부고시 제2024-289호 제3조 제2호: 19,780원/월). -/
def healthFloorAnnual2025 : Int := 12 * 19780

/-- Y2026: 2026 지역가입자 월별 보험료액 하한 (국민건강보험법 §69⑥, 시행령 §32, 시행규칙 §44③ 단서 [월 28만원 이하],
    보건복지부고시 제2025-222호 제3조 제2호 [2025.12.24 개정, 2026.01.01 시행]: "2. 지역가입자의 월별 보험료액 : 20,160원"
    [연 241,920원]; held `owners/KR/sources/nhis_health_limit_body2026_26.response.gz`, sha256 `ef5bec44...`). -/
def healthFloorAnnual2026 : Int := 12 * 20160

/-- 2025 지역가입자 건강보험료 + 장기요양보험료 (국민건강보험법 §69⑥, 시행령 §32, 보건복지부고시 제2024-289호 제2조 제2호 연 상한 54,050,040원; 노인장기요양보험법 §9①). -/
def healthSelf (biz : Int) : Int :=
  let h := min (mulDiv (pos biz) healthRateTotal 10000) healthCapAnnual2025
  h + mulDiv h ltcRatePpm (healthRateTotal * 100)

/-- 2025 지역가입자 건강보험료 + 장기요양보험료 with statutory minimum floor (시행규칙 §44③ 단서, 보건복지부고시 제2024-289호 제3조 제2호). -/
def healthSelfRegional2025 (assessed : Int) : Int :=
  let raw := mulDiv (pos assessed) healthRateTotal 10000
  let h := if pos assessed ≤ 12 * 280000 then healthFloorAnnual2025 else min (max raw healthFloorAnnual2025) healthCapAnnual2025
  h + mulDiv h ltcRatePpm (healthRateTotal * 100)

-- Y2026: 지역가입자 2026: 국민연금 9.5 % within the 2026 limits, health 7.19 % + 장기요양 0.9448 %
def pensionSelf26 (age : Nat) (biz : Int) : Int :=
  if biz ≤ 0 ∨ age ≥ 60 ∨ age < 18 then 0
  else
    let m := biz / 12
    6 * mulDiv (pensionBase 400000 6370000 m) 950 10000 + 6 * mulDiv (pensionBase 410000 6590000 m) 950 10000
-- Y2026: 국민건강보험법 §69⑥, 시행령 §32, 보건복지부고시 제2025-222호 제2조 제2호 연 상한 55,100,880원; 노인장기요양보험법 §9①
def healthSelf26 (biz : Int) : Int :=
  let h := min (mulDiv (pos biz) 719 10000) healthCapAnnual2026
  h + mulDiv h 9448 71900

/-- Y2026: 외국인 지역가입자 평균보험료(장기요양보험료 포함) 하한 (장기체류 재외국민 및 외국인에 대한 건강보험 적용기준
    [보건복지부고시 제2025-69호, 2025.04.23 시행, held `owners/KR/sources/nhis_foreign_notice_2025_69_body.html.gz` sha256 `8e32538a...` &
    `nhis_foreign_notice_2025_69_annex2.pdf` sha256 `a843ca68...`] 제6조 제1항 별표 2 제1호–제3호:
    "산정된 보험료[세대주의 체류자격이 영주(F-5) 또는 결혼이민(F-6)인 지역가입자 세대의 보험료는 제외한다]가 평균보험료에 미치지 못하는 경우에는 그 평균보험료를 보험료로 한다";
    2026년도 금액: 국민건강보험공단 공지 `2026년도 보험료율 기준 안내` [2025.12.26, `https://www.nhis.or.kr/nhis/together/wbhaea01000m01.do?mode=view&articleNo=11008009`,
    held `owners/KR/sources/nhis_notice_2026_11008009.html.gz`, sha256 `41cdb80c...`]:
    "○ 외국인 지역가입자 평균보험료: 158,630원 (전년대비 3.80% 인상)" [연 1,903,560원];
    2025년도 평균보험료는 공단 공식 2025 고시 미확보로 2026에만 적용). -/
def foreignFloorAnnual2026 : Int := 12 * 158630

-- Y2026: 지역가입자 건강보험료 + 장기요양보험료 with statutory minimum floor (시행규칙 §44③ 단서, 보건복지부고시 제2025-222호 제3조 제2호, 보건복지부고시 제2025-69호 별표 2 제1호–제3호, 노인장기요양보험법 §9①)
def healthSelfRegional2026 (assessed : Int) (foreignMin : Bool := false) : Int :=
  let raw := mulDiv (pos assessed) 719 10000
  let h := if pos assessed ≤ 12 * 280000 then healthFloorAnnual2026 else min (max raw healthFloorAnnual2026) healthCapAnnual2026
  let total := h + mulDiv h 9448 71900
  if foreignMin then max total foreignFloorAnnual2026 else total
-- Y2026: 국민건강보험법 §71①·§69⑥, 시행령 §41④·§32, 시행규칙 §44②, 보건복지부고시 제2025-222호 제2조 제2호 연 상한 55,100,880원; 노인장기요양보험법 §9①
def healthOnOther26Assessed (assessed : Int) : Int :=
  let h := min (mulDiv (pos assessed) 719 10000) healthCapAnnual2026
  h + mulDiv h 9448 71900
def healthOnOther26 (x : Int) : Int :=
  healthOnOther26Assessed (pos (x - 20000000))

structure SocialOut where
  pension : Int
  health : Int
  ltc : Int
  employment : Int
  /-- 직장가입자 보수 외 소득월액보험료 (국민건강보험법 §71①, 시행령 §41④: other income above 연간 2천만원, at the
  full 7.09 % + 장기요양 0.9182 %; charged later from the tax records, counted here in the year earned) -/
  healthOther : Int := 0
  deriving Repr

def SocialOut.total (s : SocialOut) : Int := s.pension + s.health + s.ltc + s.employment + s.healthOther

/-- The income NHI counts for 지역가입자 (국민건강보험법 §71②, 시행규칙 §44①·③: 이자·배당 only when their total
exceeds 1천만원, then in full; 사업소득 in full; 연금 at 100분의 50 (§44②2)). -/
def nhiOtherIncome (biz pension fin : Int) : Int :=
  pos biz + pos pension / 2 + (if fin > 10000000 then fin else 0)

/-- 국민건강보험법 시행령 제9조 제1호 (lsiSeq=289701, held `owners/KR/sources/nhis_decree_2026_body.html.gz`, sha256 `28937f350331e061`, unchanged 2025 & 2026):
    "1. 비상근 근로자 또는 1개월 동안의 소정(所定)근로시간이 60시간 미만인 단시간근로자" → 직장가입자 제외, 지역가입자 적용.
    최저임금위원회 고시 (`minwage_commission_decision.html.gz`, sha256 `ed6d0a8b77a9825c`): 2025 10,030원×720=7,221,600원; 2026 10,320원×720=7,430,400원. -/
def isPartTimeUnder60 (y wages : Int) (monthlyHours : Option Int := none) (hasMonthlyPay : Bool := false) : Bool :=
  if wages ≤ 0 || hasMonthlyPay then false
  else match monthlyHours with
    | some h => h < 60
    | none => if y = 2025 then wages < 7221600 else if y = 2026 then wages < 7430400 else false

/-- 지역가입자 연간 평가소득 (국민건강보험법 §71②, 시행령 §41①1-5, 시행규칙 §44①-③ [held `nhis_rule44_29.json`]):
    이자·배당 1천만원 초과 시 전액, 사업소득 전액, 근로·연금소득 각 100분의 50. -/
def nhiRegionalIncome (wages biz pension fin : Int) : Int :=
  pos biz + pos pension / 2 + pos wages / 2 + (if fin > 10000000 then fin else 0)

/-- 고용보험법 제10조 제2항 (lsiSeq=286253, held `owners/KR/sources/ei_act_2026_body.html.gz`, sha256 `692bbd76aa460fac`, unchanged 2025 & 2026):
    65세 이후 고용자(65세 전 계속고용 제외) 제4장 실업급여 면제. -/
def eiExempt65 (y : Int) (age : Nat) (hiredBefore65 : Bool := false) : Bool :=
  (y = 2025 || y = 2026) && age ≥ 65 && !hiredBefore65

/-- 직장가입자 보수 외 소득의 연간 평가액 (국민건강보험법 §71①, 시행령 §41④ [연간 2천만원], 시행규칙 §44①·② [보건복지부령 제1149호·제1202호, 2026]:
먼저 연간 보수 외 소득 합계에서 2천만원을 차감한 뒤 소득별 비율로 배분하여 연금소득에 100분의 50을 적용). -/
def nhiEmployeeOtherBase (biz pension fin : Int) : Int :=
  let f := if fin > 10000000 then fin else 0
  let full := pos biz + f
  let raw := full + pos pension
  if raw ≤ 20000000 then 0
  else mulDiv (raw - 20000000) (2 * full + pos pension) (2 * raw)

/-- 2025 보수 외 소득월액보험료 + 장기요양보험료 on already-assessed annual base `assessed`. -/
def healthOnOtherAssessed (assessed : Int) : Int :=
  let h := min (mulDiv (pos assessed) healthRateTotal 10000) healthCapAnnual2025
  h + mulDiv h ltcRatePpm (healthRateTotal * 100)

/-- 2025 보수 외 소득월액보험료 + 장기요양보험료 of an employee on other income `x` above 연간 2천만원 (legacy helper). -/
def healthOnOther (x : Int) : Int :=
  healthOnOtherAssessed (pos (x - 20000000))
/-- The premiums deductible under ITA §52① (건강·장기요양·고용, employee share only). -/
def SocialOut.special (s : SocialOut) (employee : Bool) : Int := if employee then s.health + s.ltc + s.employment else 0

def social (age : Nat) (wages biz : Int) (y : Int := 2025) : SocialOut :=
  if wages > 0 then
    { pension := pensionEmployee age wages y, health := healthEmployeeY y wages, ltc := ltcEmployeeY y wages,
      employment := employmentEmployeeY y wages }
  -- Y2026
  else if y = 2026 then { pension := pensionSelf26 age biz, health := healthSelf26 biz, ltc := 0, employment := 0 }
  else
    { pension := pensionSelf age biz, health := healthSelf biz, ltc := 0, employment := 0 }

/-- The OECD Taxing Wages convention for Korea (`krConvention = "oecd"`, for validation only): annual wages × rates
with no 1,000-won truncation of the 기준소득월액, the 장기요양 premium at 12.95 % of the health premium (the published
ratio; the statute's is 0.9182/7.09 = 12.9506… %, 노인장기요양보험법 §9①), each premium rounded half up. -/
def socialOecd (age : Nat) (wages : Int) (y : Int := 2025) : SocialOut :=
  let w := pos wages
  let hu (n d : Int) : Int := (2 * n + d) / (2 * d)
  { pension := if wages ≤ 0 ∨ age ≥ 60 ∨ age < 18 then 0
      else hu (45 * (min w (12 * (pensionLimitsY y).1.2) + min w (12 * (pensionLimitsY y).2.2))) 2000,
    -- 2022–2023 (round 5): the same arithmetic with that year's statutory rates (health 3.495 % / 3.545 %; LTC 12.27 % of
    -- health in 2022, 0.4541 % of wages in 2023; employment 0.85 % on average in 2022) — the rule, not a fit
    health := hu (w * (if y = 2022 then 3495 else 3545)) 100000,
    ltc := (if y = 2022 then hu (w * 3495 * 1227) 1000000000 else if y = 2023 then hu (w * 4541) 1000000 else hu (w * 4590775) 1000000000),
    employment := (if y = 2022 then hu (w * 17) 2000 else hu (w * 9) 1000) }

end KrTax26
