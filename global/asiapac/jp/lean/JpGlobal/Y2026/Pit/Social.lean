import JpGlobal.Y2026.Pit.Basic

-- Copied from the vendored 1.x `JpTax/Social.lean` by y2026/tools/pit_copy.py (namespace JpTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Employee social insurance, calendar 2025 (an ordinary employee in Tokyo)

Simplifications (stated once): wages are paid in 12 equal monthly amounts with no bonus; the 標準報酬月額 is the grade of
that monthly amount (as the 定時決定 would give); premiums are those for the 12 months of 2025 (the accrual basis: the
deduction from the following month's pay is ignored); the employer is a 協会けんぽ member in Tokyo and a 特定適用事業所
(51+ employees), so a part-timer is insured from a monthly wage of 88,000 yen (健康保険法第3条第1項第9号ロ "八万八千円
未満であること" excludes; 厚生年金保険法第12条第5号ロ likewise); 雇用保険 is taken to cover exactly the same people.

* 健康保険法第40条第1項: the 50 grades of 標準報酬月額, 58,000 to 1,390,000 yen.
* 厚生年金保険法第20条第1項 and 厚生年金保険法の標準報酬月額の等級区分の改定等に関する政令 (令和2年政令第246号) 第1条: 32
  grades, 88,000 to 650,000 yen (the statute lists 31; the cabinet order added "第三二級 六五〇、〇〇〇円 六三五、〇〇〇円
  以上" from September 2020).
* 協会けんぽ 東京支部: 健康保険料率 9.98 % (令和6年3月分から), 9.91 % (令和7年3月分から); 介護保険第2号被保険者 (age
  40–64) 11.58 % and 11.50 % including 介護 (1.60 %, 1.59 %) (協会けんぽ, 令和6年度 / 令和7年度保険料額表, r6ippan3.xlsx,
  r7ippan3.xlsx, sheet 東京). The employee pays half (健康保険法第161条第1項).
* 厚生年金保険法第81条第4項: "平成二十九年九月以後の月分 / 千分の百八十三・〇〇", half each (第82条第1項).
* 雇用保険 (労働保険の保険料の徴収等に関する法律第12条第4項, 第5項; 第31条): employee share 6/1000 for wages paid in
  April 2024 – March 2025 and 5.5/1000 from April 2025 (一般の事業).
* Withholding rounding (協会けんぽ 保険料額表 note ①): an exact half yen goes down.
-/

namespace JpTax26

/-- 健康保険法第40条第1項: (標準報酬月額, upper bound of 報酬月額, exclusive). The last grade has no upper bound. -/
def kenpoGrades : List (Int × Int) :=
  [(58000, 63000), (68000, 73000), (78000, 83000), (88000, 93000), (98000, 101000), (104000, 107000),
   (110000, 114000), (118000, 122000), (126000, 130000), (134000, 138000), (142000, 146000), (150000, 155000),
   (160000, 165000), (170000, 175000), (180000, 185000), (190000, 195000), (200000, 210000), (220000, 230000),
   (240000, 250000), (260000, 270000), (280000, 290000), (300000, 310000), (320000, 330000), (340000, 350000),
   (360000, 370000), (380000, 395000), (410000, 425000), (440000, 455000), (470000, 485000), (500000, 515000),
   (530000, 545000), (560000, 575000), (590000, 605000), (620000, 635000), (650000, 665000), (680000, 695000),
   (710000, 730000), (750000, 770000), (790000, 810000), (830000, 855000), (880000, 905000), (930000, 955000),
   (980000, 1005000), (1030000, 1055000), (1090000, 1115000), (1150000, 1175000), (1210000, 1235000),
   (1270000, 1295000), (1330000, 1355000)]

def kenpoTop : Int := 1390000

/-- 厚生年金保険法第20条第1項 with 令和2年政令第246号第1条. -/
def kouseiGrades : List (Int × Int) :=
  [(88000, 93000), (98000, 101000), (104000, 107000), (110000, 114000), (118000, 122000), (126000, 130000),
   (134000, 138000), (142000, 146000), (150000, 155000), (160000, 165000), (170000, 175000), (180000, 185000),
   (190000, 195000), (200000, 210000), (220000, 230000), (240000, 250000), (260000, 270000), (280000, 290000),
   (300000, 310000), (320000, 330000), (340000, 350000), (360000, 370000), (380000, 395000), (410000, 425000),
   (440000, 455000), (470000, 485000), (500000, 515000), (530000, 545000), (560000, 575000), (590000, 605000),
   (620000, 635000)]

def kouseiTop : Int := 650000

/-- The grade of an annual wage `w` paid in 12 equal months: the first grade whose upper bound the monthly amount does
not reach ("円未満"), compared in annual terms to avoid fractions. -/
def stdMonthly (grades : List (Int × Int)) (top : Int) (w : Int) : Int :=
  match grades.find? (fun (_, hi) => decide (w < 12 * hi)) with
  | some (std, _) => std
  | none => top

def kenpoStd (w : Int) : Int := stdMonthly kenpoGrades kenpoTop w
def kouseiStd (w : Int) : Int := stdMonthly kouseiGrades kouseiTop w

/-- Ordinary employee at a covered workplace (健康保険法第3条第1項, 厚生年金保険法第9条):
positive wages (`w > 0`). The 88,000 yen monthly wage exclusion (健康保険法第3条第1項第9号ロ,
厚生年金保険法第12条第5号ロ) applies only to short-time workers (短時間労働者, < 3/4 of regular
hours/days), not to ordinary employees. -/
def insuredEmployee (w : Int) : Bool := decide (w > 0)

/-- Months of the year insured as an employee (厚生年金保険法 12条 1号-5号, 健康保険法 3条 1項 9号, 2025-2026): 30 or more
hours a week (3/4 of 40) is ordinary cover, all year; 20-29 hours only at a 特定適用事業所 (51 or more insured staff),
not a student, and with a monthly wage of 88,000 yen or more until 30 September 2026 (the 2025 pension reform law
removes that test from 1 October 2026: October-December, 3 months); under 20 hours none. -/
def coverMonths (y w hours staff : Int) (student : Bool) : Nat :=
  if w ≤ 0 then 0
  else if hours ≥ 30 then 12
  else if hours < 20 || staff < 51 || student then 0
  else if w ≥ 12 * 88000 then 12
  else if y == 2026 then 3 else 0

/-- Health (and, for ages 40–64, 介護) rate, in hundred-thousandths, for each month of 2025: January and February are
令和6年度 months (9.98 % / 11.58 %), March to December 令和7年度 (9.91 % / 11.50 %). -/
def healthRate (month : Nat) (kaigo : Bool) : Int :=
  if month ≤ 2 then (if kaigo then 11580 else 9980) else (if kaigo then 11500 else 9910)

/-- 雇用保険 employee rate in hundred-thousandths (1/1000 = 100): 6/1000 to March 2025, 5.5/1000 from April. -/
def koyoRate (month : Nat) : Int := if month ≤ 3 then 600 else 550

/-- 令和6年 (2024; tests round 3): 協会けんぽ 東京, 令和5年度 rates for January–February 2024 (r50213tokyo.pdf,
`refs/kyoukai/r5_tokyo.pdf`: "健康保険料率：令和5年3月分～" 10.00 %, with 介護 11.82 %) and 令和6年度 from March (r6ippan3.xlsx:
9.98 % / 11.58 %); 雇用保険 6/1000 for the whole of 2024 (令和5年度 and 令和6年度, as cited above). -/
def healthRateY (y : Int) (month : Nat) (kaigo : Bool) : Int :=
  -- Y2026: 協会けんぽ 東京 令和8年度 from March: 9.85 % (half 4.925 %), 介護 1.62 % (errata); 子ども・子育て支援金
  -- 0.23 % (half 0.115 %) from April, collected with the health premium; January-February the 令和7年度 rates
  if y = 2026 then (if month ≤ 2 then (if kaigo then 11500 else 9910)
    else (if kaigo then 11470 else 9850) + (if month ≥ 4 then 230 else 0)) else
  -- 2022–2023 (round 6): 東京 r30213tokyo.pdf (令和3年3月分～ 9.84 % / 11.64 %), r40213tokyo.pdf (令和4年3月分～ 9.81 % / 11.45 %),
  -- r50213tokyo.pdf (令和5年3月分～ 10.00 % / 11.82 %), `refs/kyoukai/r0[345]_tokyo.pdf`
  if y = 2022 then (if month ≤ 2 then (if kaigo then 11640 else 9840) else (if kaigo then 11450 else 9810))
  else if y = 2023 then (if month ≤ 2 then (if kaigo then 11450 else 9810) else (if kaigo then 11820 else 10000)) else
  if y = 2024 then (if month ≤ 2 then (if kaigo then 11820 else 10000) else (if kaigo then 11580 else 9980))
  else healthRate month kaigo

/-- 雇用保険 employee share by month (徴収法 第31条第1項: half of the rate less the 二事業 part, 3.5/1000): 2022 January–March
(令和3年度: 令和三年厚生労働省告示第四十号 (令和三年二月十二日), "令和三年四月一日から令和四年三月三十一日までの雇用保険率は、
千分の九", made under 第十二条第八項 (and 第五項・第十項, 附則第十一条第二項); with the rate changed under 第八項, 第十二条第十項 reads
the 二事業率 of 第六項 as "千分の三" (徴収法 as of 2022-01-01, `law/choshuho_2022-01-01.xml`), so (9 − 3)/2 =) 3/1000; the 告示
from the 厚生労働省 法令等データベース, `law/mhlw/koyo_r3_kokuji40.txt`, dataId 00012190, round 8);
April–September 2022 附則第11条第3項 "千分の九・五" → 3/1000; October 2022 – March 2023 附則第11条第1項 "千分の十三・五" → 5/1000;
from April 2023 第12条第4項 "千分の十五・五" → 6/1000 (`law/choshuho_2022-04-01.xml`, `_2022-10-01`, `_2023-04-01`). -/
def koyoRateY (y : Int) (month : Nat) : Int :=
  -- Y2026: 雇用保険 employee 5.5/1000 to March 2026, 5/1000 from April (労働保険徴収法 12)
  if y = 2026 then (if month ≤ 3 then 550 else 500) else
  if y = 2024 then 600
  else if y = 2022 then (if month ≤ 9 then 300 else 500)
  else if y = 2023 then (if month ≤ 3 then 500 else 600)
  else koyoRate month

/-- Final statutory business class; official FY2024/25/26 employee special-rate increment.
    General-rate exceptions are classified as general by the supplied final facts.
    Owner generator input: owners/JP/employee_business_patch.json. -/
def koyoBusinessRateY (y : Int) (month : Nat) (businessClass : String) : Int :=
  koyoRateY y month +
    (if (y == 2025 || y == 2026) &&
      (businessClass == "agriculture_forestry_fishery_sake" || businessClass == "construction")
     then 100 else 0)

structure SocialOut where
  kenpoStd : Int
  kouseiStd : Int
  health : Int      -- 健康保険 (and 介護 when aged 40–64), employee share, year
  pension : Int     -- 厚生年金, employee share, year
  koyo : Int        -- 雇用保険, employee share, year
  deriving Repr, Inhabited

def SocialOut.total (o : SocialOut) : Int := o.health + o.pension + o.koyo

def months : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

/-- Pay for month `m` of an annual wage `w` in 12 near-equal whole-yen instalments (the remainder in December). -/
def monthPay (w : Int) (m : Nat) : Int := if m = 12 then w - 11 * (w / 12) else w / 12

/-- L057 (reviewer D5 2026-12-12): the adult's final employment-insurance membership (`jpEmploymentInsuranceStatus`), was a
String compared with "insured" / "excluded"; `unstated` (absent or `""`) and `other` (any other text) both leave the
ordinary-worker estimate to decide, as before. -/
inductive EmpInsStatus where
  | insured | excluded | unstated | other (text : String)
  deriving Repr, BEq, Inhabited
def EmpInsStatus.ofString : String → EmpInsStatus
  | "insured" => .insured | "excluded" => .excluded | "" => .unstated | s => .other s

/-- L057 (reviewer D5 2026-12-12): the insured establishment's prefecture (`jpHealthPrefecture`), was a String compared with
"Osaka": the model holds the 協会けんぽ rates of Tokyo (every prefecture but Osaka) and Osaka (2026); `unstated` and
`other` read the Tokyo rates, as before. -/
inductive HealthPrefecture where
  | osaka | unstated | other (name : String)
  deriving Repr, BEq, Inhabited
def HealthPrefecture.ofString : String → HealthPrefecture
  | "Osaka" => .osaka | "" => .unstated | s => .other s
-- provenance: regression (the typed readings select the same inputs as the text comparisons they replace)
#guard ["insured", "excluded", "", "Insured", "none"].all fun s =>
  (EmpInsStatus.ofString s == .insured) == (s == "insured") && (EmpInsStatus.ofString s == .excluded) == (s == "excluded")
#guard ["Osaka", "", "osaka", "Tokyo"].all fun s => (HealthPrefecture.ofString s == .osaka) == (s == "Osaka")

/-- The employee contributions of one person for 2025: `w` annual wages, `age` on 31 December 2025 (used for the
whole year). Health insurance up to 74 (from 75 the 後期高齢者医療制度), 介護 40–64 (介護保険法第9条第2号), 厚生年金
under 70 (厚生年金保険法第9条). -/
/- Owner JP supplementary generator: owners/JP/profile_patch.json.
HealthInsuranceAct3/40/160/161; PensionAct9/20/81/82; EmploymentInsuranceAct4.
Osaka official R8_27osaka.pdf: March2026 health10.13%, with care11.75%;
April2026 support0.23%, employee half. Jan-Feb use R7 Osaka10.24%/11.83%.
The full-time-officer fact attests ordinary insured remunerated status, no
concurrent employee capacity, constant full-year regular pay and no bonuses.
The supplied prefecture is the insured establishment's prefecture. -/
def social (w age : Int) (y : Int := 2025) (prefecture : HealthPrefecture := .unstated) (fullTimeOfficer : Bool := false) (employmentBusinessClass : String := "") (employmentInsuranceStatus : EmpInsStatus := .unstated)
    (ordinaryEmployeeEstimate : Bool := true) (cover : Nat := 12) (koyoCover : Bool := true) : SocialOut :=
  let officer := y == 2026 && fullTimeOfficer
  -- `cover`: months insured as an employee (coverMonths); `koyoCover`: employment insurance (20 hours, not a student)
  let insured := if officer then decide (w > 0) else insuredEmployee w && cover > 0
  -- EmploymentInsuranceAct4-6: final ordinary membership is independent of health eligibility.
  -- Employment Insurance Act arts. 4(1), 6: only the ordinary-worker estimate presumes membership.
  -- The statutory receipt needs final status; an unresolved premium is not an exemption.
  let employmentInsured := if officer then false
    else if (y == 2025 || y == 2026) && employmentInsuranceStatus == EmpInsStatus.insured then decide (w > 0)
    else if (y == 2025 || y == 2026) && employmentInsuranceStatus == EmpInsStatus.excluded then false
    else insuredEmployee w && koyoCover && (ordinaryEmployeeEstimate || (y != 2025 && y != 2026))
  let koyo := if !employmentInsured then 0 else
    months.foldl (fun acc m => acc + rhd (monthPay w m * koyoBusinessRateY y m employmentBusinessClass) 100000) 0
  if !insured then { kenpoStd := 0, kouseiStd := 0, health := 0, pension := 0, koyo } else
  let hs := kenpoStd w
  let ps := kouseiStd w
  let kaigo := decide (40 ≤ age ∧ age ≤ 64)
  let cm := months.filter (fun m => m + cover > 12)  -- the insured months, the last `cover` of the year
  let health := if age ≥ 75 then 0 else
    cm.foldl (fun acc m =>
      if y == 2026 && prefecture == HealthPrefecture.osaka then
        let rate := if m <= 2 then (if kaigo then 11830 else 10240)
          else (if kaigo then 11750 else 10130)
        -- Separate printed health/care and support half-amounts; payroll deduction note1.
        acc + rhd (hs * rate) 200000 +
          (if m >= 4 then rhd (hs * 230) 200000 else 0)
      else acc + rhd (hs * healthRateY y m kaigo) 200000) 0
  let pension := if age ≥ 70 then 0 else (cm.length : Int) * rhd (ps * 18300) 200000
  { kenpoStd := hs, kouseiStd := ps, health, pension, koyo }

/-- **`--oecd` only (convention mode; the statute is `social` above).** The OECD Taxing Wages arithmetic for Japan,
found in tests round 1 (`improve-emerging/IMPROVE.md`): flat rates on the annual wage with no 標準報酬月額 grades
and no monthly rounding: 健康保険 at half the 協会けんぽ national average rate of 10.00 % (not the Tokyo rate), no
介護保険 premium at any age (the statute charges it from 40, 介護保険法第9条第2号), 厚生年金 at 9.15 % on wages up to
12 × 650,000 yen (the top grade), 雇用保険 at 5.5/1000 for the whole year (the statute: 6/1000 until March 2025). The OECD
reports 14.70 % of earnings for every household at or below the pension ceiling and 13.04 % at 167 % of the AW. -/
def socialOecd (w age : Int) (y : Int := 2025) : SocialOut :=
  if !insuredEmployee w then { kenpoStd := 0, kouseiStd := 0, health := 0, pension := 0, koyo := 0 } else
  let hu (n d : Int) : Int := (2 * n + d) / (2 * d)
  { kenpoStd := 0, kouseiStd := 0,
    health := if age ≥ 75 then 0 else hu (w * 5) 100,
    pension := if age ≥ 70 then 0 else hu (min w (12 * kouseiTop) * 915) 10000,
    -- 雇用保険: the fiscal-year rate from April of the tax year, all year (round-1 convention rule): 5.5/1000 for 2025,
    -- 6/1000 for 2024 (令和6年度; round 4 — the OECD's own 2024 description was not reachable, so this is the rule, not a fit)
    koyo := hu (w * (if y = 2024 ∨ y = 2023 then 60 else if y = 2022 then 30 else 55)) 10000 }

end JpTax26
