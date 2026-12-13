import JpGlobal.Pit
import TaxKernel.Global2.Employer
import TaxKernel.Keys
import JpGlobal.ChargeIds

/-!
# Japan 2025: employer social insurance and the office tax (2200, 3000)
Rates from the official tables (B: the acts' rate articles not re-read this session): 厚生年金保険法 art. 81 (4) 18.3 %
(employer half 9.15 %, standard monthly remuneration capped at 650,000: 7.8 m a year); 健康保険法 art. 160 協会けんぽ Tokyo
9.91 % (half 4.955 %, monthly cap 1.39 m); 雇用保険 (徴収法 art. 12, FY2025 general 1.45 %, employer 0.9 %); 子ども・子育て
拠出金 0.36 % (employer only, 厚生年金 base). 事業所税 従業者割 (地方税法 art. 701-42, 0.25 % of payroll, designated cities,
more than 100 employees).

Session 12 (registry sample, year in force): the FY2025 rates had been applied to the whole calendar year. 協会けんぽ Tokyo
was 9.98 % (half 4.99 %) from March 2024 to February 2025 and 9.91 % (4.955 %) from March 2025; 雇用保険 一般の事業 was
15.5/1000 in FY2024 (employer 9.5/1000) and 14.5/1000 from April 2025 (employer 9/1000; the employee share 6 -> 5.5/1000).
Source: PwC Worldwide Tax Summaries, Japan individual other taxes, Internet Archive 2025-01-13 (reviewed 9 Jul 2024: 4.99 %,
0.60 %) and 2025-12-16 (reviewed 2 Jul 2025: 4.955 % from March 2025, 0.55 % from April 2025) - secondary, B; the employer
share follows from the totals (two-business 3.5/1000 on the employer). Wages spread evenly over the year: health 2/12 at
4.99 % + 10/12 at 4.955 %; employment insurance 3/12 at 0.95 % + 9/12 at 0.9 %.
-/

namespace JpGlobal.Social
open TaxKernel TaxKernel.Global

/-- Labour Insurance Collection Act art.12; MHLW FY2025 leaflet LL070207保01:
https://www.mhlw.go.jp/content/001401966.pdf
Employer rates per thousand: general 9.5 then 9, agriculture/forestry/fishery/sake
10.5 then 10, construction 11.5 then 11. January-March use FY2024; April-December FY2025.
The leaflet's named non-seasonal exceptions use the general rate. A supplied sector is
the statutory business classification; absent facts preserve the general-business default. -/
def employmentNumerator2025 (f : EmployerFacts) : Int :=
  let sectors := f.sectors.getD []
  if sectors.any (["horticultural_services", "cattle_horse_breeding", "dairy", "poultry", "pig_farming", "inland_aquaculture", "general_rate_seafarers"].contains) then 1095
  else if sectors.contains "construction" then 1335
  else if sectors.any (["agriculture", "forestry", "fishery", "sake_manufacturing"].contains) then 1215
  else 1095

def employmentPayroll2025 (g : CanonGlobal) : List Charge :=
  if g.year != 2025 || g.company.payroll ≤ 0 then [] else
  let numerator := employmentNumerator2025 (companyEmployer g)
  [charge .sscEmployer "雇用保険料 (employer payroll, 2025 statutory business category)"
    g.company.payroll pos (fun b => divR .down (numerator * b) 120000)
    (event := "payroll") (level := .social) (bearer := .employer)
    (statute := "労働保険徴収法 art.12; MHLW FY2025 LL070207保01: employer category rate, Jan-Mar FY2024 and Apr-Dec FY2025; regular insured payroll")]

/-- Employees Pension Insurance Act arts.20(1),21,22,81(3)-(4),82(1).
The 2025-07-01 statute supplies grades1-31; Cabinet Order2020No246 art.1
adds grade32 from September2020 (635000 or more -> standard650000).
https://laws.e-gov.go.jp/law/329AC0000000115
https://laws.e-gov.go.jp/law/502CO0000000246
Regular remuneration is constant over twelve months, without bonuses; eligibility
continues to be the existing ordinarily insured employee assumption. The grade
is selected from annualised band boundaries to retain fractional monthly pay. -/
def pensionStandardAnnual2025 (w : Int) : Int :=
  if w <= 0 then 0 else
  let bands : List (Int × Int) :=
    [(93000, 88000), (101000, 98000), (107000, 104000), (114000, 110000),
     (122000, 118000), (130000, 126000), (138000, 134000), (146000, 142000),
     (155000, 150000), (165000, 160000), (175000, 170000), (185000, 180000),
     (195000, 190000), (210000, 200000), (230000, 220000), (250000, 240000),
     (270000, 260000), (290000, 280000), (310000, 300000), (330000, 320000),
     (350000, 340000), (370000, 360000), (395000, 380000), (425000, 410000),
     (455000, 440000), (485000, 470000), (515000, 500000), (545000, 530000),
     (575000, 560000), (605000, 590000), (635000, 620000)]
  bands.foldr (fun band acc => if w < 12 * band.1 then 12 * band.2 else acc) 7800000

def pensionBaseFor (g : CanonGlobal) (w : Int) : Int :=
  if g.year == 2025 then pensionStandardAnnual2025 w else min (pos w) 7800000

/-- Employees Pension Insurance Act arts.20-22,81,82 and Cabinet Order2020No246 art.1.
https://laws.e-gov.go.jp/law/329AC0000000115
https://laws.e-gov.go.jp/law/502CO0000000246
The explicit fact supplies ordinary insured status for all employees under70,
without EmployeesPensionFund membership or bonuses. Regular pay is constant for
twelve months. Equal annual wages use q/q+1 to preserve the supplied payroll. -/
def companyPensionEnabled2025 (g : CanonGlobal) : Bool :=
  -- EmployeesPensionInsuranceAct20/81/82; official FY2026 table confirms unchanged32grades.
  (g.year == 2025 || g.year == 2026) && g.entity == .company && g.company.employees > 0 &&
    g.company.payroll > 0 &&
    (g.raw.getObjValAs? Bool "jpCompanyPensionInsured").toOption.getD false

/-- EmployeesPensionInsuranceAct20(1): "標準報酬月額は、被保険者の報酬月額に基づき".
Act81(3): "標準報酬月額及び標準賞与額にそれぞれ保険料率を乗じて得た額";
Act82(1): "それぞれ保険料の半額を負担する". JPS R07/R08 official tables:
"全額18.300％ 折半額9.150％",32 grades, unchanged for2025/2026.
Source URLs, original words beside every grade, dates and hashes:
Y26D/sources/jp_assessed_grades_source.json. National Japan.
Each explicit array entry supplies one legally assessed monthly remuneration
for one employee; employer-borne contributions leave entity net unchanged.
The confirmation certifies that each assessment applies throughout all twelve
months at this employer, with no exempt periods, bonuses or multiple-employer
allocation; ordinary insured status and no pension-fund membership remain required.
Actual assessment decisions and eligibility are supplied facts, not inferred. -/
def companyPensionDeclaredRequested (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .company &&
    ((g.raw.getObjVal? TaxKernel.K.«jpCompanyPensionStandardMonthlyRemuneration».name).isOk ||
     (g.raw.getObjVal? TaxKernel.K.«jpCompanyPensionAssessedGradesConfirmed».name).isOk)

def companyPensionDeclaredBase (g : CanonGlobal) : Option Int :=
  if !companyPensionEnabled2025 g ||
      (g.raw.getObjValAs? Bool "jpCompanyPensionAssessedGradesConfirmed").toOption != some true then none else
  match (g.raw.getObjValAs? (Array Int) "jpCompanyPensionStandardMonthlyRemuneration").toOption with
  | none => none
  | some grades =>
    let valid : List Int := [88000, 98000, 104000, 110000, 118000, 126000, 134000, 142000, 150000, 160000, 170000, 180000, 190000, 200000, 220000, 240000, 260000, 280000, 300000, 320000, 340000, 360000, 380000, 410000, 440000, 470000, 500000, 530000, 560000, 590000, 620000, 650000]
    if grades.size != g.company.employees || !grades.toList.all valid.contains then none else
      some (12 * grades.toList.foldl (· + ·) 0)

def companyPensionDeclaredNotes (g : CanonGlobal) : List String :=
  if !companyPensionDeclaredRequested g then [] else
  if (companyPensionDeclaredBase g).isNone then
    ["Company pension uncomputed: explicit assessed-grade request is incomplete or invalid. Requires ordinary insured company employees, positive payroll/count, one valid assessed monthly remuneration per employee, and jpCompanyPensionAssessedGradesConfirmed=true for twelve full contribution months without bonuses, exempt periods or multiple-employer allocation. No pension amount computed from an invalid request."]
  else
    ["Company pension uses the supplied legally assessed monthly remuneration for each employee, confirmed for twelve full contribution months. Actual grade/eligibility decisions are supplied facts; partial periods, reassessment, bonuses, exempt periods, pension-fund membership and multiple-employer allocation are outside this profile."]

def companyPension2025 (g : CanonGlobal) : List Charge :=
  if !companyPensionEnabled2025 g then [] else
  let n : Int := g.company.employees
  let q := g.company.payroll / n
  let r := g.company.payroll % n
  let base? := if companyPensionDeclaredRequested g then companyPensionDeclaredBase g else
    some ((n-r) * pensionStandardAnnual2025 q + r * pensionStandardAnnual2025 (q+1))
  match base? with
  | none => []
  | some base =>
    [charge .sscEmployer "厚生年金保険料 (company ordinary insured workforce)"
    g.company.payroll (fun _ => base) (fun b => divR .down (915 * b) BP)
    (event := "payroll") (level := .social) (bearer := .employer)
    (statute := (if companyPensionDeclaredRequested g then "厚生年金保険法20(1),81(3)-(4),82(1); 令和2年政令246号1; JPS R07/R08: explicit individual assessed monthly remuneration for twelve full months, employer9.15percent, no bonuses/exempt periods/multiple-employer allocation" else "厚生年金保険法 arts.20-22,81,82;令和2年政令246号 art.1; ordinary insured company workforce,32 remuneration grades,12constantmonths,no bonuses;employer half of18.3percent") ++ (if g.year == 2026 then "; 2026: official JapanPensionService R08ryougaku.pdf, FY2026 edition read26November2026; 全額18.300％ 折半額9.150％; standard remuneration grades88000..650000; PensionAct20/81/82 and Order246/2020art1" else ""))]

/-- EmploymentInsuranceAct4-6 and CollectionAct11/31: final ordinary status
by adult index, separate from health/pension membership. Owner source/conditions:
owners/JP/LAW_EMPLOYMENT_STATUS.md. Missing facts are handled by the separate unresolved-status predicate;
full-time officers attest no concurrent worker capacity and are outside this input profile. -/
def ordinaryEmploymentExcluded (g : CanonGlobal) (i : Nat) : Bool :=
  let officer := (g.household.raw.getObjValAs? Bool "jpFullTimeOfficer").toOption.getD false
  let a := adultJson g i
  let status := (a.getObjValAs? String "jpEmploymentInsuranceStatus").toOption.getD ""
  (g.year == 2025 || g.year == 2026) && !officer && status == "excluded"


/-- EmploymentInsuranceAct4(1): "適用事業に雇用される労働者であつて、第六条各号に掲げる者以外のもの".
Act6 includes "一週間の所定労働時間が二十時間未満である者" and expected31day exclusion.
Both2025/2026dated official versions and full conditions:
Y26D/sources/jp_employment_status_source.json. Wages alone do not resolve membership. -/
def ordinaryEmploymentUnresolved (g : CanonGlobal) (i : Nat) : Bool :=
  let officer := (g.household.raw.getObjValAs? Bool "jpFullTimeOfficer").toOption.getD false
  let state := ((adultJson g i).getObjValAs? String "jpEmploymentInsuranceStatus").toOption
  (g.year == 2025 || g.year == 2026) && !officer &&
    state != some "insured" && state != some "excluded"

def ordinaryEmploymentNotes (args : List String) (g : CanonGlobal) : List String :=
  if args.contains "--oecd" || g.entity != .household then [] else
  if g.year != 2026 && g.household.adults.zipIdx.any (fun (a,i) => a.wages > 0 && ordinaryEmploymentUnresolved g i) then
    ["2200 Japan employer employment insurance uncomputed for an ordinary adult whose jpEmploymentInsuranceStatus is missing or unresolved. Employment Insurance Act arts. 4(1) and 6 require covered worker status and no statutory exclusion. The employee premium is also uncomputed: neither that premium nor its deduction is included. The receipt is partial, not an exemption. Supply the final insured or excluded status for each adult for the complete period."]
  else []

def legacyFam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun args g _ => if g.entity == .company then employmentPayroll2025 g else
      -- Employees Pension Insurance Act arts. 9, 14(5), supp. 4-3(1),(7):
      -- age 71 at year end was at least 70 throughout the year; a voluntary
      -- older member is charged only when employer sharing is explicitly confirmed.
      let pensionAdults := g.household.adults.zipIdx.filter fun (a, k) => a.wages > 0 &&
        (g.year != 2025 || a.age < 71 ||
          ((adultJson g k).getObjValAs? Bool "jpOlderVoluntaryPensionEmployerHalf").toOption.getD false)
      (pensionAdults.map fun (a, k) =>
        charge .sscEmployer "厚生年金保険料 (employer, 9.15 %)" (chargeId := some JpGlobal.ChargeIds.LegacyEmployerPension) a.wages (pensionBaseFor g) (fun b => divR .down (915 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := if g.year == 2025 then "厚生年金保険法 arts.20-22,81,82; 令和2年政令246号 art.1: standard remuneration grades, employer half of18.3%" else "厚生年金保険法 art. 81 (4) (18.3 %, half)"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "健康保険料 (協会けんぽ Tokyo, employer 4.99 % Jan-Feb, 4.955 % from Mar 2025)" (chargeId := some JpGlobal.ChargeIds.LegacyEmployerHealth) a.wages (fun w => 12 * JpTax.kenpoStd w) (fun b => divR .down (59530 * b) 1200000) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "健康保険法 arts. 40, 160, 161; 協会けんぽ 東京 9.98 % (to Feb 2025), 9.91 % (from Mar 2025), by months"))
      -- 健康保険法40,156,161 and 介護保険法9(2): Tokyo category-2 care,
      -- on assessed standard remuneration; R7 already includes care.
      ++ (if g.year == 2025 && !(R7Social.enabled g.raw) then
        ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0 && decide (40 ≤ a.age ∧ a.age < 65)).map fun (a, k) =>
          charge .sscEmployer "介護保険料 (Tokyo employer, 2025)" a.wages (fun w => 12 * JpTax.kenpoStd w) (fun b => divR .down (955 * b) 120000) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "健康保険法40,156,161; 介護保険法9(2); Tokyo Kyokai Kenpo FY2024/FY2025 care rates"))
        else [])
      ++ ((g.household.adults.zipIdx.filter fun (a, k) => a.wages > 0 && !((ordinaryEmploymentExcluded g k || ordinaryEmploymentUnresolved g k) && !args.contains "--oecd")).map fun (a, k) =>
        let numerator := if g.year == 2025 then employmentNumerator2025 (employerOf g k) else 1095
        charge .sscEmployer
          (if numerator == 1095 then "雇用保険料 (employer 0.95 % Jan-Mar, 0.9 % from Apr 2025)"
            else "雇用保険料 (employer, 2025 statutory business category)")
          a.wages pos (fun b => divR .down (numerator * b) 120000) (event := s!"adult {k + 1}")
          (level := .social) (bearer := .employer)
          (statute := if numerator == 1095 then "労働保険徴収法 art. 12 (一般の事業: FY2024 15.5/1000, employer 9.5; FY2025 14.5/1000, employer 9), by months"
            else "労働保険徴収法 art.12; MHLW FY2025 LL070207保01: agriculture/forestry/fishery/sake employer 10.5 then 10 per thousand; construction 11.5 then 11; Jan-Mar/Apr-Dec weighting"))
      -- 子ども・子育て支援法69,70(1): regular pay uses the insured worker's pension standard remuneration.
      ++ (pensionAdults.map fun (a, k) =>
        charge .sscEmployer "子ども・子育て拠出金 (0.36 %)" a.wages (pensionBaseFor g) (fun b => divR .down (36 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "子ども・子育て支援法69,70(1); employer 0.36% on standard pension remuneration")) }

/-- Explicit period and prefecture facts select R7 monthly health/pension charges. -/
def fam0 : Family :=
  { legacyFam0 with run := fun args g prior =>
      let existing := if R7Social.enabled g.raw then
        R7Social.charges g ++ ((legacyFam0.run args g prior).filter fun c =>
          !(c.isId JpGlobal.ChargeIds.LegacyEmployerHealth || c.isId JpGlobal.ChargeIds.LegacyEmployerPension))
        else legacyFam0.run args g prior
      existing ++ companyPension2025 g }

/-- 事業所税 従業者割: 0.25 % of the payroll of employers with more than 100 employees in designated cities. -/
def jigyoshoF : Family :=
  { name := "3000 事業所税 従業者割", covers := [.payroll],
    run := fun _ g _ => if g.entity != .company || g.company.employees ≤ 100 then [] else
      [charge .payroll "事業所税 従業者割 (0.25 %)" g.company.payroll id (fun b => divR .down (25 * b) BP) (level := .local) (statute := "地方税法 art. 701-42 (designated cities)")] }

/-- NationalPensionAct7(1)(i),87-90-2; mandatory CategoryI residents20-59.
https://laws.e-gov.go.jp/law/334AC0000000141
JPS official computed monthly amounts FY2024/FY2025 (including partial payments):
https://www.nenkin.go.jp/service/kokunen/hokenryo/hensen.html
PaymentClass is the final fraction payable for the entire period, not a claim
inferred from current profit. CalendarMonth 0 means a confirmed full calendar year;
1..12 identifies one insured month. An insured person need not have business income. -/
def nationalMonthly2025 (oldPeriod : Bool) (cls : String) : Int :=
  match cls with
  | "exempt" => 0
  | "half" => if oldPeriod then 8490 else 8760
  | "quarter" => if oldPeriod then 4250 else 4380
  | "threeQuarters" => if oldPeriod then 12740 else 13130
  | _ => if oldPeriod then 16980 else 17510

/-- Final CategoryI status is supplied; the wage/income proxy does not determine it. -/
def nationalPeriodEnabled (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity != .company &&
    (g.raw.getObjValAs? Bool "jpNationalPensionCategoryI").toOption.getD false

private def identifiedNationalAdult? (g : CanonGlobal) (index : Nat) : Option Lean.Json := do
  let household := (g.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD g.raw
  let people ← ((household.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?).toOption
  if (g.raw.getObjVal? TaxKernel.K.«jpNationalPensionPerson».name).isOk then
    guard ((g.raw.getObjValAs? Nat "jpNationalPensionPerson").toOption == some index)
  else guard (people.size == 1)
  let adult ← people[index]?
  let age ← (adult.getObjValAs? Nat "age").toOption
  guard (20 ≤ age && age < 60 && (!(adult.getObjVal? TaxKernel.K.«taxResident».name).isOk ||
    (adult.getObjValAs? Bool "taxResident").toOption == some true))
  return adult

def nationalParticipant (g : CanonGlobal) (a : Adult) (index : Nat) : Bool :=
  -- 国民年金法7(1)(i),87(2),88: assessment belongs to the identified insured person, not also to the spouse.
  decide (a.age >= 20 && a.age < 60 && a.wages <= 0) &&
    ((a.selfEmployment > 0 && !(g.raw.getObjVal? TaxKernel.K.«jpNationalPensionPerson».name).isOk) ||
      (a.wages == 0 && (identifiedNationalAdult? g index).isSome &&
      ((g.raw.getObjValAs? String "jpNationalPensionPaymentClass").toOption.any
        (["normal", "half", "quarter", "threeQuarters", "exempt"].contains ·)) &&
      ((g.raw.getObjValAs? Int "jpNationalPensionCalendarMonth").toOption.any (fun month => 0 ≤ month && month ≤ 12))))

/-- JPS hensen, updated2026-04-01: "令和8年4月～令和9年3月"
"定額￥17,920 半額納付￥8,960 4分の1納付￥4,480 4分の3納付￥13,440".
January-March2026 use the expressly overlapping FY2025 published amounts. -/
def nationalMonthly (year : Int) (oldPeriod : Bool) (cls : String) : Int :=
  if year != 2026 then nationalMonthly2025 oldPeriod cls else
  if oldPeriod then nationalMonthly2025 false cls else
  match cls with
  | "exempt" => 0
  | "half" => 8960
  | "quarter" => 4480
  | "threeQuarters" => 13440
  | _ => 17920

def nationalPension2025 (g : CanonGlobal) : List Charge :=
  if !nationalPeriodEnabled g then [] else
  let hj := (g.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD g.raw
  if (hj.getObjVal? TaxKernel.K.«nationalInsurance».name).isOk then [] else
  let m := (g.raw.getObjValAs? Int "jpNationalPensionCalendarMonth").toOption.getD 0
  let cls := (g.raw.getObjValAs? String "jpNationalPensionPaymentClass").toOption.getD "normal"
  if m < 0 || m > 12 then [] else
  let due := if m == 0 then 3 * nationalMonthly g.year true cls + 9 * nationalMonthly g.year false cls
    else nationalMonthly g.year (m <= 3) cls
  (g.household.adults.zipIdx.filter (fun (a, i) =>
    nationalParticipant g a i)).map fun (a, i) =>
      if a.selfEmployment ≤ 0 then
        flatCharge .sscSelf "国民年金保険料 (第1号被保険者)" due (event := s!"adult {i + 1}, calendarMonth {m}")
          (level := .social) (statute := "国民年金法7(1)(i),87-90-2; 日本年金機構 保険料の変遷; confirmed Category I period and payable class")
      else
      charge .sscSelf "国民年金保険料 (第1号自営業者)" a.selfEmployment id (fun _ => due)
        (event := s!"adult {i + 1}, calendarMonth {m}") (level := .social) (bearer := .entity)
        (statute := "国民年金法7/87-90-2;JPS hensen updated2026-04-01,FY2024/FY2025/FY2026;finaleligibleCategoryIandpaymentclass;month0fullcalendar year;assessment separate from paid amounts")

def nationalFamily2025 : Family :=
  { name := "2300 National pension CategoryI self-employed", covers := [.sscSelf],
    run := fun _ g _ => nationalPension2025 g }


def nationalUnsupported (g : CanonGlobal) : List String :=
  let household := (g.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD g.raw
  -- 国民年金法87(2)・(3); JPS 保険料の変遷: an unspecified insured period has dated monthly rates, not an annual total.
  let monthly := fun (cls : String) =>
    let rate := if cls == "normal" then "At the ordinary unreduced rate" else s!"For the stated payable class ({cls})"
    s!"{rate}, each covered month costs JPY {nationalMonthly g.year true cls} in January-March and JPY {nationalMonthly g.year false cls} in April-December {g.year}. No number of insured months or actual payment is inferred."
  let cls := if !(g.raw.getObjVal? TaxKernel.K.«jpNationalPensionPaymentClass».name).isOk then "normal" else
    (g.raw.getObjValAs? String "jpNationalPensionPaymentClass").toOption.getD ""
  let rateNotes := if ["normal", "half", "quarter", "threeQuarters", "exempt"].contains cls then [monthly cls] else []
  let scope := "For one resident, supply jpNationalPensionCategoryI, jpNationalPensionCalendarMonth (0 only for a confirmed full year; 1-12 for a single month) and jpNationalPensionPaymentClass. In a multi-adult household use jpNationalPensionPerson (zero-based adult index) for the identified insured person."
  if !nationalPeriodEnabled g then
    if (g.year == 2025 || g.year == 2026) && !g.companyOnly && !(household.getObjVal? TaxKernel.K.«nationalInsurance».name).isOk &&
        !(g.raw.getObjVal? TaxKernel.K.«jpNationalPensionCategoryI».name).isOk && g.household.adults.zipIdx.any (fun (_, index) =>
          (identifiedNationalAdult? g index).any (fun adult =>
            ((adult.getObjValAs? Int "wages").toOption.getD 0 == 0) &&
            ((adult.getObjValAs? Int "selfEmployment").toOption.getD 0 ≤ 0) &&
            ["retirementAllowance", "retirementLumpSum", "terminationPayment"].any (fun key =>
              (adult.getObjValAs? Int key).toOption.getD 0 > 0))) then
      ["National pension unassessed: retirement receipts do not establish Category I status or insured months. " ++ scope] ++ rateNotes
    else []
  else ["NationalPension CategoryI: final Japan-resident eligibility throughout the period, age 20-59, not CategoryII/III or an excluded old-age beneficiary. " ++ scope ++ " Existing unindexed positive-business assessments remain separate. Under National Pension Act art. 88 the spouse and household head are jointly liable for the insured person's premium; this is not a second premium. Assessment does not establish who actually paid or their deductible payment. Existing nationalInsurance takes precedence. Municipal health requires a separate assessment."] ++
    (if !(g.raw.getObjVal? TaxKernel.K.«jpNationalPensionCalendarMonth».name).isOk && !(household.getObjVal? TaxKernel.K.«nationalInsurance».name).isOk &&
        g.household.adults.zipIdx.any (fun (adult, index) => adult.selfEmployment ≤ 0 && adult.wages == 0 && (identifiedNationalAdult? g index).isSome) then
       rateNotes else [])

def families : List Family := [fam0, jigyoshoF, nationalFamily2025]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  ordinaryEmploymentNotes args g ++
  companyPensionDeclaredNotes g ++
  (if companyPensionEnabled2025 g && !companyPensionDeclaredRequested g then
    [(if g.company.employees > 1 then "Company pension: employees are declared ordinarily insured,under70,outside an EmployeesPensionFund and without bonuses. The model splits aggregate annual payroll as evenly as possible across employees and assumes constant regular pay throughout the year. The pension amount is conditional on this allocation, which the jpCompanyPensionInsured flag does not separately certify. Actual worker remuneration or assessed grades are needed to determine contributions for other allocations. Company health and childcare remain uncomputed; partial periods,changes in assessed pay and eligibility decisions require further facts." else "Company pension: all employees declared ordinarily insured,under70,not members of an EmployeesPensionFund;equal annual pay across12constantmonths,no bonuses. Assessment grades88000..650000monthly. Company health and childcare remain uncomputed; partial periods,changes in assessed pay and eligibility decisions require further facts.")] else []) ++
  (if R7Social.enabled g.raw then R7Social.unsupported g else
  (if g.year != 2025 && g.household.adults.any (fun a => a.age ≥ 40 && a.age < 65 && a.wages > 0) then ["介護保険料 (40-64, 1.59 %) not modelled"] else [])
  ++ (if g.household.adults.any (fun a => a.wages > 0) then ["労災保険 (by industry) and bonus caps not modelled; 協会けんぽ rate taken for Tokyo"] else [])


  ++ (if g.year == 2025 && g.entity == .company && g.company.payroll > 0 && !companyPensionEnabled2025 g then
    ["Company payroll: employment insurance assumes regular insured employees and evenly paid 2025 wages; pension, health and childcare contributions on company payroll remain uncomputed. Sector means the statutory business classification; certain seafarer exceptions require additional facts."] else [])

  ++ (if g.year == 2025 && g.household.adults.any (fun a => a.wages > 0) then
    ["Employer pension uses32standard remuneration grades with88000monthly floor and650000ceiling. Constant regular monthly pay, no bonus, and ordinary insured status are assumed; short-time eligibility, age70exceptions, changes in assessed pay and pension-fund membership require further facts. Employee PIT contributions retain their existing calculation."] else [])


  ++ nationalUnsupported g)


-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employmentNumerator2025 { sectors := some ["construction"] } == 1335
#guard employmentNumerator2025 { sectors := some ["agriculture"] } == 1215
#guard employmentNumerator2025 { sectors := some ["agriculture", "dairy"] } == 1095
#guard (employmentPayroll2025 { id := "p", year := 2025, household := { id := "p" }, company := { payroll := 1000000 } }).map (·.due) == [9125]

-- EmploymentInsuranceAct4-6: this internal fixture omits final insured status.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 6000000 }] } } []).map (·.due) == [549000, 297650, 47750, 21600]

end JpGlobal.Social

-- B1 statute tests: begin (expected grades parsed from law/egov/kosei_nenkin_2026-12-11.txt and kosei_toukyu_seirei_2026-12-11.txt, not the model output)
-- provenance: statute (厚生年金保険法 第二十条第一項 table, 第一級 「八八、〇〇〇円」「九三、〇〇〇円未満」 ... 第三一級 「六二〇、〇〇〇円」「六〇五、〇〇〇円以上」, as read by 令和二年政令第二百四十六号 第一条: 第三一級 「六〇五、〇〇〇円以上　六三五、〇〇〇円未満」, 第三二級 「六五〇、〇〇〇円」「六三五、〇〇〇円以上」; every grade at its lowest and highest monthly remuneration, constant over twelve months: annual standard = 12 x standard monthly, quoted)
#guard ([12, 1115988, 1116000, 1211988, 1212000, 1283988, 1284000, 1367988, 1368000, 1463988, 1464000, 1559988, 1560000, 1655988, 1656000, 1751988, 1752000, 1859988, 1860000, 1979988, 1980000, 2099988, 2100000, 2219988, 2220000, 2339988, 2340000, 2519988, 2520000, 2759988, 2760000, 2999988, 3000000, 3239988, 3240000, 3479988, 3480000, 3719988, 3720000, 3959988, 3960000, 4199988, 4200000, 4439988, 4440000, 4739988, 4740000, 5099988, 5100000, 5459988, 5460000, 5819988, 5820000, 6179988, 6180000, 6539988, 6540000, 6899988, 6900000, 7259988, 7260000, 7619988, 7620000, 8820000].map JpGlobal.Social.pensionStandardAnnual2025) == [1056000, 1056000, 1176000, 1176000, 1248000, 1248000, 1320000, 1320000, 1416000, 1416000, 1512000, 1512000, 1608000, 1608000, 1704000, 1704000, 1800000, 1800000, 1920000, 1920000, 2040000, 2040000, 2160000, 2160000, 2280000, 2280000, 2400000, 2400000, 2640000, 2640000, 2880000, 2880000, 3120000, 3120000, 3360000, 3360000, 3600000, 3600000, 3840000, 3840000, 4080000, 4080000, 4320000, 4320000, 4560000, 4560000, 4920000, 4920000, 5280000, 5280000, 5640000, 5640000, 6000000, 6000000, 6360000, 6360000, 6720000, 6720000, 7080000, 7080000, 7440000, 7440000, 7800000, 7800000]
-- B1 statute tests: end
