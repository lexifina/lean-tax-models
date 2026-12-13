import CzGlobal.Y2026.Pit.Tax

-- Copied from the vendored 1.x `CzTax/Social.lean` by y2026/tools/pit_copy.py (namespace CzTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Contributions (2025)

Employee (ZPSZ § 7 odst. 1 písm. d), § 15a; ZPVZP § 2, § 3; ZVZP § 9 odst. 2): computed month by month on a wage paid
evenly (the yearly amount split into 11 equal months and a December remainder), each month's premium rounded up
(ZPSZ § 7 odst. 3: "Pojistné se zaokrouhluje na celé koruny směrem nahoru"; ZPVZP § 2 odst. 2 the same). The social
base stops at the yearly ceiling 48 × average wage (§ 15a odst. 1–2). Health has no ceiling; the employee's third is
taken as one third of the rounded total premium, rounded up (payroll convention; the statute says only "z jedné
třetiny zaměstnanec", ZVZP § 9 odst. 2). Below the minimum base (the minimum wage) the employee pays 13,5 % of the
difference (ZPVZP § 3 odst. 10).

OSVČ (ZPSZ § 5b, § 14, § 15a odst. 5–6; ZPVZP § 3a): yearly, on 55 % (pension) / 50 % (health) of the § 7 base, with
the 2025 minimum bases for a hlavní činnost, and for a vedlejší činnost (taken here as: the person is also an
employee) the rozhodná částka of zákon 155/1995 § 10 odst. 2 and the vedlejší minimum; the pension base shares the
48 × average wage ceiling with the employee base (§ 15a odst. 6).

Paušální režim (§ 7a, § 38lk ZDP; ZPSZ § 14 odst. 3; ZPVZP § 3a odst. 5): fixed monthly amounts by band.
-/

namespace CzTax26

/-- Employee social security (6,5 % pension + 0,6 % sickness) for a year's wage `w`, with the ceiling. -/
def eeSocial (w : Int) : Int := (cappedMonthly eeSocialRate socialCeiling (monthsOf (pos w))).1

/-- Employee health insurance: one third of the rounded 13,5 % premium each month, plus the 13,5 % on the shortfall
below the minimum base when `minBase` is true (ZPVZP § 3 odst. 10). -/
def eeHealthMonth (minBase : Bool) (w : Int) : Int :=
  let total := bpCeil w healthRate
  let third := cdiv total healthEeDen
  let short := if minBase && w < healthMinBaseEe then bpCeil (healthMinBaseEe - w) healthRate else 0
  third + short

def eeHealth (minBase : Bool) (w : Int) : Int :=
  if w ≤ 0 then 0 else ((monthsOf w).map (eeHealthMonth minBase)).foldl (· + ·) 0

/-- **`cztax --oecd` only (convention mode).** The OECD Taxing Wages arithmetic for Czechia (tests round 1,
`improve-emerging/IMPROVE.md`): the employee rates applied once to the annual wage, rounded half up once,
with no month-by-month rounding up (the statute: ZPSZ § 7 odst. 3, ZPVZP § 2 odst. 2, `eeSocial` above). Social:
7,1 % up to the annual ceiling 48 × average wage (§ 15a). -/
def eeSocialOecd (w : Int) : Int := (2 * min (pos w) socialCeiling * eeSocialRate + 10000) / 20000

/-- `--oecd` only: health at one third of 13,5 % (4,5 %) of the annual wage, half up once; the minimum-base top-up
(ZPVZP § 3 odst. 10) on the annual shortfall. -/
def eeHealthOecd (minBase : Bool) (w : Int) : Int :=
  if w ≤ 0 then 0 else
  let third := (2 * w * healthRate + 3 * 10000) / (2 * 3 * 10000)
  let short := if minBase && w < 12 * healthMinBaseEe then bpCeil (12 * healthMinBaseEe - w) healthRate else 0
  third + short

/-! ### Any tax year (tests round 2): the same rules with the year's rate, ceiling and minimum wage (`YearP`) -/

def eeSocialAt (rate ceiling w : Int) : Int := (cappedMonthly rate ceiling (monthsOf (pos w))).1

def eeHealthMonthAt (minWageM : Int) (minBase : Bool) (w : Int) : Int :=
  let total := bpCeil w healthRate
  let third := cdiv total healthEeDen
  let short := if minBase && w < minWageM then bpCeil (minWageM - w) healthRate else 0
  third + short

def eeHealthAt (minWageM : Int) (minBase : Bool) (w : Int) : Int :=
  if w ≤ 0 then 0 else ((monthsOf w).map (eeHealthMonthAt minWageM minBase)).foldl (· + ·) 0

def eeSocialOecdAt (rate ceiling w : Int) : Int := (2 * min (pos w) ceiling * rate + 10000) / 20000

def eeHealthOecdAt (minWageM : Int) (minBase : Bool) (w : Int) : Int :=
  if w ≤ 0 then 0 else
  let third := (2 * w * healthRate + 3 * 10000) / (2 * 3 * 10000)
  let short := if minBase && w < 12 * minWageM then bpCeil (12 * minWageM - w) healthRate else 0
  third + short
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem eeSocialAt_2025 (w : Int) : eeSocialAt eeSocialRate socialCeiling w = eeSocial w := rfl
theorem eeHealthAt_2025 (b : Bool) (w : Int) : eeHealthAt healthMinBaseEe b w = eeHealth b w := rfl

/-- Employer social security (24,8 %) and employer health (two thirds), for the s.r.o. regime. -/
def erSocial (w : Int) : Int := (cappedMonthly erSocialRate socialCeiling (monthsOf (pos w))).1

def erHealth (w : Int) : Int :=
  if w ≤ 0 then 0 else
  ((monthsOf w).map (fun m => let t := bpCeil m healthRate; t - cdiv t healthEeDen)).foldl (· + ·) 0

/-- OSVČ pension insurance for a year with § 7 base `profit`; `side` = vedlejší činnost; `eeBase` = the employee
base already used against the 48 × average-wage ceiling. -/
def seSocial (profit : Int) (side : Bool) (eeBase : Int) : Int :=
  let share := bpFloor (pos profit) seSocialShare
  let base :=
    if side then (if pos profit ≥ seSideThreshold then max share (12 * seMinBaseSide) else 0)
    else max share (12 * seMinBaseMain)
  let base := min base (pos (socialCeiling - eeBase))
  bpCeil base seSocialRate

/-- OSVČ health insurance: 50 % of the § 7 base, at least 12 × 23 279 Kč unless the person is also an employee
paying at least on the minimum base (ZPVZP § 3a odst. 3 písm. b)). -/
def seHealth (profit : Int) (side : Bool) : Int :=
  let base := pos profit / 2
  let base := if side then base else max base (12 * seHealthMinMonthly)
  bpCeil base healthRate

-- monitor:begin (y2026 monitor M1)
/-- Y2026 (monitor M1): the OSVČ contributions with the tax year's minimum bases, rozhodná částka and ceiling
(`Params` monitor block), with upward assessment-base rounding on the owned 2025 and 2026 years. -/
def seSocialY (y : Int) (profit : Int) (side : Bool) (eeBase : Int) : Int :=
  -- 589/1992 §5d: "zaokrouhlují na celé koruny směrem nahoru", 2025 and 2026.
  -- Separate base and premium rounding; owners/CZ/SE_SOCIAL_ROUNDING_LAW.md.
  let share := if y == 2025 || y == 2026 then bpCeil (pos profit) seSocialShare
    else bpFloor (pos profit) seSocialShare
  let base :=
    if side then (if pos profit ≥ seSideThresholdY y then max share (12 * seMinBaseSideY y) else 0)
    else max share (12 * seMinBaseMainY y)
  let base := min base (pos (seCeilingY y - eeBase))
  bpCeil base seSocialRate

def seHealthY (y : Int) (profit : Int) (side : Bool) : Int :=
  let base := pos profit / 2
  let base := if side then base else max base (seHealthMinAnnualY y)
  bpCeil base healthRate

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [0, 100000, 400000, 3000000].all (fun p => seSocialY 2025 p false 0 == seSocial p false 0 && seSocialY 2025 p true 0 == seSocial p true 0
  && seHealthY 2025 p false == seHealth p false && seHealthY 2024 p false == seHealth p false)
-- provenance: statute (ZPVZP § 3a odst. 2; NV 365/2025 Sb. § 1: 46 278 × 1,0581 = 48 966,75 → 48 967; min base 12 × 24 483,5 = 293 802;
--   profit 100 000 → half 50 000 < 293 802 → 13,5 % × 293 802 = 39 663,27 → rounded up "na celé koruny směrem nahoru" = 39 664;
--   profit 1 234 567 → half 617 283 (floor of 617 283,5) > min → 617 283 × 13,5 % = 83 333,205 → 83 334)
#guard seHealthY 2026 100000 false == 39664 && seHealthY 2026 1234567 false == 83334
-- monitor:end

/-- Paušální režim: the yearly income-tax part and the yearly contributions (social + health) for a band. -/
def pausalYearTax (band : Nat) : Int := 12 * pausalTax band
def pausalYearSocial (band : Nat) : Int :=
  12 * bpCeil (pausalSocialBase band) seSocialRate + 12 * bpCeil (pausalHealthYear band / 12) healthRate

/-- § 2a odst. 5: the receipts limit of each band, given the § 7 odst. 7 expense class of the receipts (80, 60 or
other). -/
def pausalLimit (band : Nat) (ratePct : Int) : Int :=
  if band = 1 then (if ratePct = 80 then 2000000 else if ratePct = 60 then 1500000 else 1000000)
  else if band = 2 then (if ratePct = 80 || ratePct = 60 then 2000000 else 1500000)
  else 2000000

/-- The lowest band whose limit the receipts do not exceed (0 = none). -/
def pausalBandFor (receipts ratePct : Int) : Nat :=
  if receipts ≤ pausalLimit 1 ratePct then 1
  else if receipts ≤ pausalLimit 2 ratePct then 2
  else if receipts ≤ pausalLimit 3 ratePct then 3 else 0
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem pausal_band1_month : pausalTax 1 + bpCeil (pausalSocialBase 1) seSocialRate
    + bpCeil (pausalHealthYear 1 / 12) healthRate = 8716 := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem pausal_band2_month : pausalTax 2 + bpCeil (pausalSocialBase 2) seSocialRate
    + bpCeil (pausalHealthYear 2 / 12) healthRate = 16745 := by decide
theorem pausal_band3_month : pausalTax 3 + bpCeil (pausalSocialBase 3) seSocialRate
    + bpCeil (pausalHealthYear 3 / 12) healthRate = 27139 := by decide

end CzTax26

-- B5 statute tests: begin (Kč a month; expected values by arithmetic from the anchored rates (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (ZPVZP § 2 odst. 1 "13,5 % z vyměřovacího základu", odst. 2 rounded up to whole crowns; ZVZP § 9 odst. 2 "z jedné třetiny zaměstnanec", via anchor anchor_A11_CzTax26_healthEeDen): monthly wage 30 000 / 50 000 / 40 001 Kč, no minimum-base top-up
#guard CzTax26.eeHealthMonth false 30000 == 1350
#guard CzTax26.eeHealthMonth false 50000 == 2250
#guard CzTax26.eeHealthMonth false 40001 == 1801
-- B5 statute tests: end

-- B12 exact checks: begin (Kč; tax year 2026; expected values computed by hand from the quoted 2026 law and the anchored values; not the model's output)
-- Law: ZDP 586/1992 Sb. as in force 1.1.2026 (law/zdp_gl_20260101.txt, sha256 c3e0eaac…505d, e-Sbírka ELI cz/sb/1992/586/2026-01-01);
-- ZPSZ 589/1992 and ZPVZP 592/1992 as in force 1.1.2026 (law/zpsz_gl_20260101.txt, law/zpvzp_gl_20260101.txt).
-- Helper: 2026 computeTax inputs (threshold 36 x 48 967 = 1 762 812; § 35c odst. 4 test 6 x 22 400 = 134 400)
-- provenance: statute (ZDP § 16 odst. 1 "a) 15 % pro část základu daně do 36násobku průměrné mzdy a b) 23 % pro část základu daně přesahující 36násobek průměrné mzdy", odst. 2 "zaokrouhleného na celá sta Kč dolů"; daňový řád § 146 odst. 1 rounded up to the crown; § 35ba odst. 1 písm. a) "základní slevu ve výši 30 840 Kč", via anchors anchor_A11_CzTax26_threshold23_2026, anchor_CzTax26_slevaPoplatnik)
-- wages 1 987 654: base rounded 1 987 600; 15 % x 1 762 812 = 264 421.80 + 23 % x 224 788 = 51 701.24 -> 316 123.04 -> 316 124; - 30 840 = 285 284
#guard (CzTax26.computeTax { wages := 1987654, thr23 := (CzTax26.yearP 2026).threshold23, bonusIncomeMinY := (CzTax26.yearP 2026).bonusIncomeMin }).roundedBase == 1987600
#guard (CzTax26.computeTax { wages := 1987654, thr23 := (CzTax26.yearP 2026).threshold23, bonusIncomeMinY := (CzTax26.yearP 2026).bonusIncomeMin }).tax16 == 316124
#guard (CzTax26.computeTax { wages := 1987654, thr23 := (CzTax26.yearP 2026).threshold23, bonusIncomeMinY := (CzTax26.yearP 2026).bonusIncomeMin }).finalTax == 285284
-- provenance: statute (ZDP § 35c odst. 1 "15 204 Kč ročně na jedno dítě, 22 320 Kč ročně na druhé dítě", odst. 3 "daňový bonus uplatnit, pokud jeho výše činí alespoň 100 Kč", odst. 4 "příjem podle § 6 nebo 7 alespoň ve výši šestinásobku minimální mzdy"; minimum wage 2026 22 400 Kč (356/2025 Sb.), via anchors anchor_A11_CzTax26_childCredit, anchor_A11_CzTax26_minWage_2026)
-- wages 150 001, two children: base 150 000 -> 22 500 tax, sleva 22 500 used, bonus 15 204 + 22 320 = 37 524
#guard (CzTax26.computeTax { wages := 150001, childCredits := 15204 + 22320, thr23 := (CzTax26.yearP 2026).threshold23, bonusIncomeMinY := (CzTax26.yearP 2026).bonusIncomeMin }).finalTax == -37524
-- income test at 6 x 22 400 = 134 400: wages 134 399 -> no bonus (0); 134 400 -> bonus 15 204 (tax 20 160 cleared by the sleva)
#guard (CzTax26.computeTax { wages := 134399, childCredits := 15204, thr23 := (CzTax26.yearP 2026).threshold23, bonusIncomeMinY := (CzTax26.yearP 2026).bonusIncomeMin }).finalTax == 0
#guard (CzTax26.computeTax { wages := 134400, childCredits := 15204, thr23 := (CzTax26.yearP 2026).threshold23, bonusIncomeMinY := (CzTax26.yearP 2026).bonusIncomeMin }).finalTax == -15204
-- bonus below 100 Kč is not paid: wages 300 000 -> tax 45 000 - sleva 30 840 = 14 160; child credit 14 259 leaves 99 < 100 -> bonus 0; 14 260 leaves 100 -> bonus 100
#guard (CzTax26.computeTax { wages := 300000, childCredits := 14259, thr23 := (CzTax26.yearP 2026).threshold23, bonusIncomeMinY := (CzTax26.yearP 2026).bonusIncomeMin }).bonus == 0
#guard (CzTax26.computeTax { wages := 300000, childCredits := 14260, thr23 := (CzTax26.yearP 2026).threshold23, bonusIncomeMinY := (CzTax26.yearP 2026).bonusIncomeMin }).bonus == 100
-- provenance: statute (ZDP § 5 odst. 3 loss of § 7/§ 9 against §§ 7-10 only; § 15 odst. 1 gifts "přesáhne 2 % ze základu daně anebo činí alespoň 1000 Kč", "nejvýše 15 % ze základu daně"; § 15 odst. 3-4 interest "nesmí překročit 150 000 Kč"; § 15 odst. 5-6 "nejvýše 48 000 Kč", only the monthly part above the maximum state-contribution level (1 700 Kč); § 35ba odst. 1 písm. b) / § 35ba sleva na manžela "24 840 Kč", via anchors anchor_CzTax26_mortgageCap, anchor_CzTax26_retirementCap, anchor_CzTax26_slevaManzel, anchor_A11_CzTax26_giftDeduction)
-- wages 2 345 678, § 7 profit 123 457, § 9 loss -50 000 -> base 2 345 678 + 73 457 = 2 419 135; deductions 5 000 + 150 000 (of 160 000) + min(70 001 - 20 400, 48 000) = 203 000;
-- rounded 2 216 100; 15 % x 1 762 812 + 23 % x 453 288 = 368 678.04 -> 368 679; slevy 30 840 + 24 840 = 55 680 -> 312 999; child 15 204 -> 297 795
#guard (CzTax26.computeTax { wages := 2345678, seProfit := 123457, rentBase := -50000, gifts := 5000, mortgage := 160000, retirement := 70001, spouseCredit := true, childCredits := 15204, thr23 := (CzTax26.yearP 2026).threshold23, bonusIncomeMinY := (CzTax26.yearP 2026).bonusIncomeMin }).deductions == 203000
#guard (CzTax26.computeTax { wages := 2345678, seProfit := 123457, rentBase := -50000, gifts := 5000, mortgage := 160000, retirement := 70001, spouseCredit := true, childCredits := 15204, thr23 := (CzTax26.yearP 2026).threshold23, bonusIncomeMinY := (CzTax26.yearP 2026).bonusIncomeMin }).tax16 == 368679
#guard (CzTax26.computeTax { wages := 2345678, seProfit := 123457, rentBase := -50000, gifts := 5000, mortgage := 160000, retirement := 70001, spouseCredit := true, childCredits := 15204, thr23 := (CzTax26.yearP 2026).threshold23, bonusIncomeMinY := (CzTax26.yearP 2026).bonusIncomeMin }).finalTax == 297795
-- provenance: statute (ZDP § 9 odst. 4 "ve výši 30 % z příjmů podle odstavce 1, nejvýše však do částky 600 000 Kč", via anchor anchor_CzTax26_rentExpenseCap): 30 % x 1 234 567 = 370 370 (floor); 2 345 678 -> cap 600 000
#guard CzTax26.rentExpenses 1234567 == 370370
#guard CzTax26.rentExpenses 2345678 == 600000
-- provenance: statute (ZDP § 36 odst. 2 "činí 15 %", "zaokrouhluje na celé koruny dolů", via anchor anchor_CzTax26_withholdingRate): 15 % x 123 457 = 18 518.55 -> 18 518
#guard CzTax26.withheld 123457 == 18518
-- provenance: statute (ZDP § 21 odst. 1 "Sazba daně činí 21 %", base "zaokrouhleného na celé tisíce Kč dolů", via anchor anchor_CzTax26_citRate): 1 234 567 -> 1 234 000 x 21 % = 259 140
#guard CzTax26.cit 1234567 == 259140
-- provenance: statute (ZPSZ § 7 odst. 1 písm. d) "u zaměstnance 7,1 % z vyměřovacího základu", § 15a maximum base 48 x 48 967 = 2 350 416; premium per month rounded up ("zaokrouhluje na celé koruny směrem nahoru"), via anchors anchor_A11_CzTax26_eeSocialRate_2026, anchor_A11_CzGlobal_Y2026_Social_c0_ceiling)
-- 2 600 003 a year = 11 x 216 666 + 216 677; months 1-10 2 166 660 base, month 11 the remaining 183 756, month 12 0:
-- 10 x ceil(15 383.286) = 10 x 15 384 + ceil(13 046.676) = 13 047 -> 166 887
#guard CzTax26.eeSocialAt (CzTax26.yearP 2026).eeSocialRate (CzTax26.yearP 2026).socialCeiling 2600003 == 166887
-- 654 321 a year = 11 x 54 526 + 54 535: 11 x ceil(3 871.346) = 11 x 3 872 + ceil(3 871.985) = 3 872 -> 46 464
#guard CzTax26.eeSocialAt (CzTax26.yearP 2026).eeSocialRate (CzTax26.yearP 2026).socialCeiling 654321 == 46464
-- provenance: statute (ZPVZP § 2 odst. 1 "13,5 % z vyměřovacího základu"; § 3 odst. 6 "Minimálním vyměřovacím základem je minimální mzda" 22 400 Kč in 2026, top-up "13,5 % z rozdílu těchto základů"; ZVZP one third employee, via anchors anchor_CzTax26_healthRate, anchor_A11_CzTax26_healthEeDen, anchor_A11_CzTax26_minWage_2026)
-- 180 007 a year = 11 x 15 000 + 15 007: month 15 000: ceil(2 025)/3 -> 675 + ceil(13,5 % x 7 400 = 999) = 1 674; month 15 007: 2 026 -> 676 + ceil(998.055) 999 = 1 675; 11 x 1 674 + 1 675 = 20 089
#guard CzTax26.eeHealthAt (CzTax26.yearP 2026).minWage true 180007 == 20089
-- 654 321 a year without top-up: 11 x ceil(ceil(7 361.01)/3) = 11 x ceil(7 362/3) = 11 x 2 454 + ceil(7 362.225 -> 7 363)/3 -> 2 455 = 29 449
#guard CzTax26.eeHealthAt (CzTax26.yearP 2026).minWage false 654321 == 29449
-- provenance: statute (ZDP § 38lk odst. 7 "Záloha poplatníka v paušálním režimu na daň z příjmů činí a) 100 Kč pro první pásmo paušálního režimu, b) 4 963 Kč pro druhé pásmo paušálního režimu a c) 9 320 Kč pro třetí pásmo paušálního režimu" a month, via anchor anchor_A11_CzTax26_pausalTax): 12 x 100 = 1 200; 12 x 4 963 = 59 556; 12 x 9 320 = 111 840
#guard CzTax26.pausalYearTax 1 == 1200 && CzTax26.pausalYearTax 2 == 59556 && CzTax26.pausalYearTax 3 == 111840
-- B12 exact checks: end
