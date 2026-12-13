import TaxKernel.World2
import TaxKernel.WellFormed

/-!
# Syria: tax on wages and salaries (ضريبة الرواتب والأجور), 2025

Access tier B (rescue pass 3). Law as of 1 September 2023 (Legislative Decree 30/2023) with the minimum exempt amount
of 2025 taken from the Minister of Finance's statements (official secondary). A new income-tax law for 2026 was
announced in 2025 (SANA, 16 July and 6 September 2025); it is not this year's law.

Texts read:
* Law No. 24 of 2003 on Income Tax (parliament.gov.sy text, WIPO Lex details/20751, `sy/law/rescue3/sy025ar.pdf`):
  art. 66 (who is taxed), art. 67 (exemptions: (ب) the armed forces, internal security and firemen; (هـ) "معاشات
  التقاعد ... وتعويضات التسريح" pensions and end-of-service pay), art. 70 (net income = gross less "(1) قيمة
  الاشتراكات المقتطعة من رواتب وأجور العاملين لقاء الاشتراك في نظام التأمينات الاجتماعية", (2) expense
  allowances, (3) representation allowances), art. 71 (part months), art. 73 ("المكلف الذي تتناوله أحكام الأبواب
  الأول ... والرابع ... لا يستفيد من الحد الأدنى المعفى إلا مرة واحدة ويمكنه اختيار الحد الأكثر ملاءمة له").
* Executive Instructions of Law 24/2003 (Ministry of Finance; WIPO Lex details/20767, `sy029ar.pdf`), on arts. 68-69:
  the exempt minimum "ينزل من الشريحة الأولى" (is deducted from the first band) and the worked examples: a monthly
  wage of 10,000 pays 290 (not insured) or 241 → 250 (insured: "حسم التأمينات الاجتماعية بواقع /7%/ من راتبه
  الشهري"); 40,000 pays 4,530 (not insured) or 3,970 (insured). The bands are measured on the whole net monthly
  income; the exempt minimum takes the first lira of it. Checked below with `#guard` on the 2003 table.
* Legislative Decree No. 24 of 2020 (WIPO Lex details/20783, `sy030ar.pdf`): arts. 68-69 as of 1 November 2020
  (4-18 %, exempt 50,000 a month). Superseded.
* **Legislative Decree No. 30 of 2023** (Damascus, 28 August 2023), text as published by the Ministry of
  Agriculture and Agrarian Reform (moaar.gov.sy attachment DOC-20230828-WA0025-TqMkQ3.pdf, Internet Archive capture
  20260513013715, sha256 7db503f7…; `sy/law/rescue3/ld30_2023_moaar.pdf`):
  - art. 19 (new art. 68): "أ. يحدد معدل الضريبة على دخل الرواتب والأجور بما في ذلك إضافات الدفاع الوطني ورسوم
    المدارس وحصة البلدية والمساهمة النقدية في دعم التنمية المستدامة على النحو الآتي: 5% ... بين الحد الأدنى المعفى
    و/250,000/ ل.س؛ 7% ... بين 250,001 و450,000؛ 9% ... بين 450,001 و650,000؛ 11% ... بين 650,001 و850,000؛
    13% ... بين 850,001 و1,100,000؛ 15% ... الذي يتجاوز /1,100,000/ ل.س. ب. ... بنسبة 5% عن كل دفعة مقطوعة."
  - art. 20 (new art. 69): "ينزل من الدخل الصافي الشهري حد أدنى معفى من الضريبة يعادل الحد الأدنى العام للأجور
    المحدد للعاملين بالقطاع العام."
  - art. 4 (new art. 16(a)): business profits of natural persons 10 % to 10,000,000, 14 % to 30,000,000, 18 % to
    100,000,000, 22 % to 500,000,000, 25 % above; art. 8 (new art. 20(a)): 3,000,000 a year exempt; art. 29(a): from
    the 2024 accounts.
  - art. 17(b): taxes are rounded "إلى الـ /100/ ل.س المئة ليرة سورية الأعلى" (up to the next 100).
  - art. 29(b): arts. 19-21 apply from the first month after issue (September 2023).
* The 2025 minimum exempt amount (= the public-sector general minimum wage, art. 69 as amended), official secondary:
  SANA, 20 July 2025 (sana.sy/economy/2257453): the Minister of Finance "أصدر ... تعميماً حدد بموجبه الحد الأدنى
  المعفى من ضريبة الدخل على الرواتب والأجور، بعد الزيادة الأخيرة عليها، بمبلغ وقدره 837 ألف ليرة" and "تم رفع
  الحد الأدنى ... من 279 ألف ليرة سورية إلى 837 ألف ليرة سورية", for the salaries paid to the end of 2025. The
  increase is Decree 102 of 19 June 2025 (200 % on public pay; SANA 6 July 2025, sana.sy/locals/2249611), applied
  from July 2025 (SANA 23 June 2025, sana.sy/locals/2235824). The circular itself and the 2024 decree fixing the
  279,000 minimum wage were not reached (279,000 is the Minister's rounded figure).

Household mapping (one year = 12 equal monthly payments of `wages / 12`, first `wages % 12` months one lira more):
January-June at the 279,000 exempt minimum, July-December at 837,000. Each adult is taxed alone (the tax has no
family relief). Employee social insurance: 7 % of the monthly wage, from the Ministry's worked examples (dated with the
2003 instructions; the 2025 rate in the social-insurance law was not reached), deducted under art. 70; whole liras
down. Pensions are exempt (art. 67(هـ)). `selfEmployment` = annual net profit of a natural person taxed on real
profits (art. 16(a)), with the art. 20 exempt minimum; art. 73: one exempt minimum only, the cheaper choice.
Dividends, interest (tax on movable capital income), rents and lump-sum payments are not modelled.
-/

namespace SyTax
open TaxKernel

/-- LD 30/2023 art. 19 (Law 24/2003 art. 68(a)), monthly SYP. The first band starts at 0: the exempt minimum is
taken off the bottom (Executive Instructions on art. 69: "ينزل من الشريحة الأولى"). -/
def wageSched : Schedule := Schedule.ofList
  [(0, 500), (250000, 700), (450000, 900), (650000, 1100), (850000, 1300), (1100000, 1500)]

-- provenance: property (well-formedness of the parameter record)
theorem wageSched_valid : TaxKernel.Schedule.wf wageSched = true := by decide

/-- Art. 69 as amended by LD 30/2023 art. 20 = the public-sector minimum wage: 279,000 to June 2025, 837,000 from July
2025 (Minister of Finance, SANA 20 July 2025; official secondary). -/
def exemptH1 : Int := 279000
def exemptH2 : Int := 837000
def exemptOfMonth (i : Nat) : Int := if i < 6 then exemptH1 else exemptH2

/-- LD 30/2023 art. 17(b): taxes are rounded up to the next 100 SYP. -/
def round100 (ticks : Int) : Int := (Rule.upTo 100).ofTicks ticks

/-- Monthly tax on net monthly income `net` with exempt minimum `e` (arts. 68-69). -/
def monthTaxWith (s : Schedule) (e net : Int) : Int :=
  round100 (exemptTaxOf s.ticks e (pos net))
def monthTax (e net : Int) : Int := monthTaxWith wageSched e net

/-- Employee social insurance deducted under art. 70 (7 % of the monthly wage; Executive Instructions example). -/
def siRate : Int := 7
def socialMonth (gross : Int) : Int := pos gross * siRate / 100

/-- Split an annual amount into 12 months (the first `annual % 12` get one lira more) and sum `f i month`. -/
def overYear (f : Nat → Int → Int) (annual : Int) : Int :=
  let q := annual / 12
  let r := (annual % 12).toNat
  (List.range 12).foldl (fun acc i => acc + f i (q + if i < r then 1 else 0)) 0

/-- Annual wage tax; `withExempt = false` when the art. 73 exempt minimum is used on business profits instead. -/
def wageTax (withExempt : Bool) (annual : Int) : Int :=
  if annual ≤ 0 then 0 else
  overYear (fun i m => monthTax (if withExempt then exemptOfMonth i else 0) (m - socialMonth m)) annual
def wageSocial (annual : Int) : Int := if annual ≤ 0 then 0 else overYear (fun _ m => socialMonth m) annual

/-- LD 30/2023 art. 4 (Law 24/2003 art. 16(a)) and art. 8 (art. 20(a)): annual business profits of a natural person. -/
def bizSched : Schedule := Schedule.ofList
  [(0, 1000), (10000000, 1400), (30000000, 1800), (100000000, 2200), (500000000, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem bizSched_valid : TaxKernel.Schedule.wf bizSched = true := by decide
def bizExempt : Int := 3000000
def bizTax (withExempt : Bool) (p : Int) : Int :=
  round100 (exemptTaxOf bizSched.ticks (if withExempt then bizExempt else 0) (pos p))

/-- Art. 73: one exempt minimum when both chapters apply, the cheaper choice. -/
def personTax (a : Adult) : Int × Int × Bool :=
  if a.selfEmployment ≤ 0 then (wageTax true a.wages, 0, true)
  else if a.wages ≤ 0 then (0, bizTax true a.selfEmployment, false)
  else
    let o1 := (wageTax true a.wages, bizTax false a.selfEmployment)
    let o2 := (wageTax false a.wages, bizTax true a.selfEmployment)
    if o1.1 + o1.2 ≤ o2.1 + o2.2 then (o1.1, o1.2, true) else (o2.1, o2.2, false)

-- The Executive Instructions' worked examples on the 2003 table (art. 68: 5/7/9/11/13/20 %, art. 69: 5,000 exempt;
-- art. 58 then rounded up to 10 SYP): the method (exempt taken off the first band) reproduces them exactly.
def sched2003 : Schedule := Schedule.ofList
  [(0, 500), (8000, 700), (12000, 900), (16000, 1100), (20000, 1300), (30000, 2000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched2003_valid : TaxKernel.Schedule.wf sched2003 = true := by decide
-- provenance: official-example (cited, unverified)
#guard exemptTaxOf sched2003.ticks 5000 10000 = 290 * BP
#guard exemptTaxOf sched2003.ticks 5000 9300 = 241 * BP
#guard (Rule.upTo 10).ofTicks (exemptTaxOf sched2003.ticks 5000 9300) = 250
#guard exemptTaxOf sched2003.ticks 5000 40000 = 4530 * BP
#guard exemptTaxOf sched2003.ticks 5000 37200 = 3970 * BP
#guard exemptTaxOf sched2003.ticks 5000 37400 = 4010 * BP
-- LD 30/2023 art. 19: at the top edge 1,100,000 the table is the sum of the printed band widths x rates.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wageSched.ticks 1100000 =
  (250000 * 5 + 200000 * 7 + 200000 * 9 + 200000 * 11 + 250000 * 13) * 100
-- the 2025 exempt minimum swallows whole bands: at 837,000 the first taxed lira is in the 11 % band ...
#guard monthTax exemptH2 837000 = 0 ∧ monthTax exemptH2 850000 = 1500
-- ... and at 279,000 in the 7 % band (the 5 % band is gone in 2025).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard monthTax exemptH1 279000 = 0 ∧ monthTax exemptH1 450000 = 12000
-- LD 30/2023 art. 17(b): one lira of tax is rounded up to 100.
#guard monthTax exemptH2 837010 = 100
-- art. 20: business profits, 3,000,000 exempt; at 10,000,000 the tax is 10 % of 7,000,000.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bizTax true 3000000 = 0 ∧ bizTax true 10000000 = 700000

structure Res where
  wage : Int
  biz : Int
  social : Int
  exemptOnWages : List Bool

def household (c : HouseholdLine) : Res :=
  let rs := c.adults.map personTax
  ⟨sumInts (rs.map (·.1)), sumInts (rs.map (·.2.1)), sumInts (c.adults.map fun a => wageSocial a.wages),
   rs.map (·.2.2)⟩

def out (c : HouseholdLine) : Out :=
  let r := household c
  Out.make c "SY" "SYP" (r.wage + r.biz)
    (employeeSocial := r.social)
    (detail := [Out.d "salaryTax" r.wage, Out.d "businessProfitsTax" r.biz, Out.d "socialInsurance7pct" r.social,
      Out.d "exemptMinimumJanJun" exemptH1, Out.d "exemptMinimumJulDec" exemptH2,
      Out.dStr "note" "Law 24/2003 arts. 66-73 as amended by LD 30/2023 arts. 4, 8, 17, 19-20; exempt minimum 279,000 / 837,000 a month (Minister of Finance, SANA 20 Jul 2025, official secondary); monthly tax rounded up to 100"])
    (unsupported := ["2025 exempt minimum from the Minister of Finance's statement (SANA), not from the circular or the minimum-wage decree (official secondary)",
      "employee social insurance taken at 7 % (Ministry worked example, 2003 instructions); the 2025 rate and any ceiling not verified"] ++
      (if c.adults.any (fun a => a.pension ≠ 0) then ["pensions: exempt (art. 67(هـ)); no tax computed"] else []) ++
      (if c.dividends ≠ 0 ∨ c.interest ≠ 0 then ["dividends / interest (tax on movable capital income): not modelled"] else []) ++
      (if c.rentalIncome ≠ 0 then ["rental income (real-estate taxes): not modelled"] else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains: not modelled"] else []))

def country : Country := { code := "SY", name := "Syria", currency := "SYP", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem wageSched_progressive : wageSched.progressive = true := by decide
theorem bizSched_progressive : bizSched.progressive = true := by decide

/-! ## Tax year 2026
Official sources verified:
* Law No. 24 of 13 Nov 2003 arts. 66-73 & Executive Instructions (WIPO Lex details/20751, details/20767) and
  Legislative Decree No. 30 of 28 Aug 2023 arts. 4, 8, 17, 19-20 (moaar.gov.sy; remains in force in 2026).
* Finance Decision 835/و of 24 Jun 2025 (CB Syria 2025 H1 Legislation Guide p. 8,
  cb.gov.sy/media/downloads/files/1757841704.PDF) & MoF Circular (SANA 20 Jul 2025, sana.sy/economy/2257453/):
  public-sector general minimum wage and PIT exempt minimum raised to 837,000 old SYP/mo from 1 Jul 2025.
* Presidential Decree No. 293 of 24 Dec 2025 arts. 1, 3, 8 (CB Syria, cb.gov.sy/media/downloads/files/1767168069.PDF):
  currency redenomination from 1 Jan 2026 at 100 old SYP = 1 new SYP. The model retains canonical SYP (= 100 x new SYP)
  for input/output continuity across 2025-2026.
* Presidential Decree No. 67 of 18 Mar 2026 (SANA 20 Mar 2026, sana.sy/locals/2431144/; CB Syria 2026 Q1 Legislation
  Guide p. 4, cb.gov.sy/media/downloads/files/1779346785.PDF): +50 % public-sector wages and general minimum wage raised
  to 12,560 new SYP/mo (= 1,256,000 canonical SYP/mo) effective 1 May 2026.
* Social Insurance Circular & Decision No. 1394 of 2026 (SANA 16 May 2026, sana.sy/locals/2476913/): monthly insurable
  wage floor 12,560 new SYP (= 1,256,000 canonical SYP) and ceiling 211,400 new SYP (= 21,140,000 canonical SYP)
  effective 1 June 2026.
-/

/-- 2026 monthly PIT exempt minimum (Law 24/2003 art. 69 as amended by LD 30/2023 art. 20), in canonical SYP
(= 100 x new SYP per Presidential Decree 293/2025 art. 3): 837,000 Jan-Apr, 1,256,000 May-Dec (Decree 67/2026). -/
def exempt2026JanApr : Int := 837000
def exempt2026MayDec : Int := 1256000
def exemptOfMonth2026 (i : Nat) : Int := if i < 4 then exempt2026JanApr else exempt2026MayDec

/-- 2026 monthly insurable wage floor and ceiling from 1 June 2026 (Social Insurance Decision 1394/2026, SANA
16 May 2026), in canonical SYP (= 100 x new SYP): 1,256,000 floor and 21,140,000 ceiling. -/
def siFloor2026JunDec : Int := 1256000
def siCeiling2026JunDec : Int := 21140000

/-- 2026 employee social insurance for month `i` (0 = Jan .. 11 = Dec), deducted under Law 24/2003 art. 70(c)(1) at 7 %:
Jan-May (`i < 5`): 7 % of monthly gross wage; Jun-Dec (`i >= 5`): 7 % of monthly wage clamped to
[1,256,000, 21,140,000] SYP (Decision 1394/2026), capped at monthly gross wage so withholding never exceeds pay. -/
def socialMonth2026 (i : Nat) (gross : Int) : Int :=
  if gross ≤ 0 then 0
  else if i < 5 then gross * siRate / 100
  else
    let insurable := min siCeiling2026JunDec (max siFloor2026JunDec gross)
    min gross (insurable * siRate / 100)

/-- 2026 annual wage tax; `withExempt = false` when the art. 73 exempt minimum is used on business profits instead. -/
def wageTax2026 (withExempt : Bool) (annual : Int) : Int :=
  if annual ≤ 0 then 0 else
  overYear (fun i m => monthTax (if withExempt then exemptOfMonth2026 i else 0) (m - socialMonth2026 i m)) annual

/-- 2026 annual employee social insurance contributions. -/
def wageSocial2026 (annual : Int) : Int :=
  if annual ≤ 0 then 0 else overYear socialMonth2026 annual

/-- 2026 art. 73: one exempt minimum when both wage and business-profit chapters apply, the cheaper choice. -/
def personTax2026 (a : Adult) : Int × Int × Bool :=
  if a.selfEmployment ≤ 0 then (wageTax2026 true a.wages, 0, true)
  else if a.wages ≤ 0 then (0, bizTax true a.selfEmployment, false)
  else
    let o1 := (wageTax2026 true a.wages, bizTax false a.selfEmployment)
    let o2 := (wageTax2026 false a.wages, bizTax true a.selfEmployment)
    if o1.1 + o1.2 ≤ o2.1 + o2.2 then (o1.1, o1.2, true) else (o2.1, o2.2, false)

def household2026 (c : HouseholdLine) : Res :=
  let rs := c.adults.map personTax2026
  ⟨sumInts (rs.map (·.1)), sumInts (rs.map (·.2.1)), sumInts (c.adults.map fun a => wageSocial2026 a.wages),
   rs.map (·.2.2)⟩

def out2026 (c : HouseholdLine) : Out :=
  let r := household2026 c
  Out.make c "SY" "SYP" (r.wage + r.biz)
    (employeeSocial := r.social)
    (detail := [Out.d "salaryTax" r.wage, Out.d "businessProfitsTax" r.biz, Out.d "socialInsurance7pct" r.social,
      Out.d "exemptMinimumJanApr" exempt2026JanApr, Out.d "exemptMinimumMayDec" exempt2026MayDec,
      Out.d "siFloorJunDec" siFloor2026JunDec, Out.d "siCeilingJunDec" siCeiling2026JunDec,
      Out.dStr "note" "2026: Law 24/2003 arts. 66-73 as amended by LD 30/2023 arts. 4, 8, 17, 19-20 (canonical SYP = 100 x new SYP, Presidential Decree 293/2025 arts. 1, 3, 8); monthly exempt minimum 837,000 SYP (8,370 new SYP) Jan-Apr and 1,256,000 SYP (12,560 new SYP) May-Dec (Presidential Decree 67/2026 eff. 1 May 2026, CB Syria 2026 Q1 Guide p. 4); employee SI 7 % with Jun-Dec insurable wage floor 1,256,000 SYP and ceiling 21,140,000 SYP (SI Decision 1394/2026 eff. 1 Jun 2026, SANA 16 May 2026); monthly tax rounded up to 100 SYP (1 new SYP)"])
    (unsupported := ["monetary amounts expressed in canonical model SYP (= 100 x new SYP under Presidential Decree 293/2025 art. 3)",
      "employee social insurance taken at 7 % (Law 24/2003 Executive Instructions); Jan-May 2026 insurable limits not verified, Jun-Dec 2026 floor 12,560 and ceiling 211,400 new SYP per SI Decision 1394/2026 (SANA 16 May 2026)"] ++
      (if c.adults.any (fun a => a.pension ≠ 0) then ["pensions: exempt (art. 67(هـ)); no tax computed"] else []) ++
      (if c.dividends ≠ 0 ∨ c.interest ≠ 0 then ["dividends / interest (tax on movable capital income): not modelled"] else []) ++
      (if c.rentalIncome ≠ 0 then ["rental income (real-estate taxes): not modelled"] else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains: not modelled"] else []))

def country2026 : Country := { code := "SY", name := "Syria", currency := "SYP", year := "2026", compute := out2026 }

-- 2026 boundary checks:
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wageTax2026 true 10044000 = 0
#guard wageSocial2026 10044000 = 908390
#guard wageSocial2026 24000000 = 1680000
#guard wageTax2026 true 24000000 = 1316800
#guard wageSocial2026 360000000 = 20858600
#guard wageSocial2026 120000 = 5 * 700 + 7 * 10000
#guard wageTax2026 true 120000 = 0

-- O8b pins (2026 key; expected values from the statute and hand arithmetic)
-- provenance: statute (ITL 24/2003 art. 16(a)/20(a) as replaced by LD 30/2023 arts. 4, 8: business profits of a natural person 10 % to 10,000,000, 14 % to 30,000,000, 18 % to 100,000,000, 22 % to 500,000,000, 25 % above; art. 17(b) round up to 100. 612,345,678 without exempt minimum: 1,000,000 + 2,800,000 + 12,600,000 + 88,000,000 + 28,086,419.5 = 132,486,419.5 -> 132,486,500)
#guard bizTax false 612345678 = 132486500
-- provenance: statute (same schedule: 123,456,789: 1,000,000 + 2,800,000 + 12,600,000 + 23,456,789 x 22 % = 5,160,493.58 -> 21,560,493.58 -> 21,560,500)
#guard bizTax false 123456789 = 21560500
-- provenance: statute (LD 30/2023 art. 8 (ITL art. 20(a)) exempt minimum 3,000,000 on business profits: 5,000,000 - 3,000,000 = 2,000,000 x 10 % = 200,000)
#guard bizTax true 5000000 = 200000
-- provenance: statute (LD 30/2023 art. 19 (ITL art. 68(a)) monthly bands 5/7/9/11/13/15 % from 0/250,000/450,000/650,000/850,000/1,100,000; exempt minimum taken off the first band: net 1,300,000 with exempt 1,256,000: tax(1,300,000) = 12,500 + 14,000 + 18,000 + 22,000 + 32,500 + 30,000 = 129,000; tax(1,256,000) = 122,400; 6,600)
#guard monthTax 1256000 1300000 = 6600
-- provenance: statute (art. 68(a) bands with the July 2025 exempt minimum 837,000: tax(900,000) = 12,500 + 14,000 + 18,000 + 22,000 + 6,500 = 73,000; tax(837,000) = 12,500 + 14,000 + 18,000 + 187,000 x 11 % = 20,570 -> 65,070; 7,930 -> rounded up 8,000)
#guard monthTax exemptH2 900000 = 8000
-- provenance: statute (art. 68(a) bands, exempt 279,000: tax(300,000) = 12,500 + 3,500 = 16,000; tax(279,000) = 12,500 + 2,030 = 14,530; 1,470 -> 1,500)
#guard monthTax exemptH1 300000 = 1500
-- provenance: statute (art. 68(a) bands in basis-point ticks: 1,234,567: 250,000x500 + 200,000x700 + 200,000x900 + 200,000x1100 + 250,000x1300 + 134,567x1500 = 125,000,000 + 140,000,000 + 180,000,000 + 220,000,000 + 325,000,000 + 201,850,500 = 1,191,850,500)
#guard wageSched.ticks 1234567 = 1191850500
-- provenance: statute (Executive Instructions on art. 70: employee social insurance 7 %: 1,234,567 x 7 % = 86,419.69 -> 86,419)
#guard socialMonth 1234567 = 86419
-- provenance: statute (SI Decision 1394/2026 from 1 June 2026: insurable ceiling 21,140,000: 21,140,000 x 7 % = 1,479,800)
#guard socialMonth2026 6 30000000 = 1479800
-- provenance: statute (SI Decision 1394/2026 floor 1,256,000 from June: 1,256,000 x 7 % = 87,920 on a 1,000,000 wage)
#guard socialMonth2026 6 1000000 = 87920
-- provenance: statute (Jan-May 2026 (before Decision 1394/2026): 7 % of the gross wage: 30,000,000 x 7 % = 2,100,000)
#guard socialMonth2026 0 30000000 = 2100000
-- provenance: statute (Jan-May on the uncapped basis: month index 4 (May) = 30,000,000 x 7 % = 2,100,000)
#guard socialMonth2026 4 30000000 = 2100000
-- provenance: statute (Decree 67/2026 from 1 May 2026: exempt minimum 837,000 to April (index 3), 1,256,000 from May (index 4))
#guard exemptOfMonth2026 3 = 837000 && exemptOfMonth2026 4 = 1256000
-- provenance: statute (2026 wage tax at 30,000,000 per month: Jan-May net 27,900,000, Jun-Dec net 28,520,200; art. 68(a) bands, exempt 837,000 Jan-Apr and 1,256,000 May-Dec, monthly round up to 100; 12-month sum worked out by hand-checked script = 48,840,500)
#guard wageTax2026 true 360000000 = 48840500

end SyTax
