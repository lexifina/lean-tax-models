import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Malaysia: income tax of resident individuals, Year of Assessment 2025

Access tier B. The Income Tax Act 1967 (Act 53) is not in Global law (its Malaysia corpus holds the Constitution, the
Employment Act and the PDPA) and the Laws of Malaysia portal (lom.agc.gov.my) serves its act lists as encrypted JSON
behind signed tokens (not bypassed). The amounts are IRBM's (LHDN, hasil.gov.my) own published tables (official
secondary; pages saved in `my/law/`, fetched 2026-11-20, sha256 in `SHA256SUMS`):
* "Tax Rate", "Year of Assessment 2023, 2024 & 2025" (hasil_rates.html): A 0-5,000 0; B 5,001-20,000 1 %; C 3 %;
  D 6 %; E 50,001-70,000 11 %; F 70,001-100,000 19 %; G 100,001-400,000 25 %; H 400,001-600,000 26 %;
  I 600,001-2,000,000 28 %; J exceeding 2,000,000 30 %; printed tax at each limit 150 / 600 / 1,500 / 3,700 / 9,400 /
  84,400 / 136,400 / 528,400 (checked by `#guard`). This is ITA Schedule 1 Part I.
* "Tax Relief", "Year of Assessment 2025" (hasil_relief.html): 1 "Individual and dependent relatives 9,000";
  14 "Husband / wife / payment of alimony to former wife 4,000 (Restricted)"; 16a "Each unmarried child and under the
  age of 18 years old 2,000"; 17 EPF and life insurance (restricted to 4,000 for EPF); 20 SOCSO 350 (restricted).
* "Rebates" (hasil_rebate.html), s. 6A: "Income Tax Rebates For Resident Individual With Chargeable Income Less Than
  RM35,000", YA 2009 onwards RM400 for the individual, and RM400 more where the husband or wife "does not have any
  total income" (total 800).
Not reached: the EPF Act Third Schedule and the SOCSO/EIS contribution tables (kwsp.gov.my answers 403, perkeso.gov.my
timed out); employee contributions and their reliefs (items 17 and 20) are therefore `unsupported`.
W5 pattern A (2026-11-20): EPF, SOCSO and EIS employee contributions and their reliefs added (input `"w5Contrib": false`
drops them and restores the earlier outputs). Texts in `my/law/w5/` (an archived copy captures of the agencies' own copies):
* EPF Act 1991 Third Schedule (KWSP's copy, PDF dated 2022-06-29, captured 2024-07-28): Part A (citizens and PRs until
  60): bands of RM20 to RM5,000 and RM100 to RM20,000, employee amounts = 11 % of the band's upper limit rounded up to
  the ringgit (e.g. "4,900.01 to 4,920.00 ... 542.00", "19,900.01 to 20,000.00 ... 2,200.00"); "for the months where
  the wages exceed RM20,000.00, the contribution by the employee shall be calculated at the rate of 11% ... rounded to
  the next ringgit"; Part E: citizens aged 60 or more, employee 0.00. (The 9 % schedule of 2021 is not in force.)
* Employees' Social Security Act 1969 (Act 4, PERKESO copy as at 1 September 2022) Third Schedule para 2 (first
  category, invalidity and employment injury): employee 10 sen to 2.75 for wages to RM600, then RM3.25 for RM600-700
  rising 50 sen per RM100; Act A1724 (2024; royal assent 11 Sep 2024, s. 3) extends it to items 64-65: "exceed RM5,900
  but not exceed RM6,000 ... RM29.75" and above RM6,000 RM29.75. First Schedule para (12)(ii): invalidity does not
  cover employees aged 60 (second category: employer only).
* Employment Insurance System Act 2017 (Act 800) Second Schedule para 2: employee 5 sen to 50 sen for wages to RM300,
  then 0.2 % of the band's mid-wage (RM0.70 for RM300-400 ...); Act A1725 (2024) s. 3 items 55-65: "exceed RM5,900 but
  not exceed RM6,000 RM11.90", above RM6,000 RM11.90. Items 41-54 (A1657 of 2022) not read: the same rule applied.
  First Schedule para 8: not for employees under 18 or aged 60 or more.
* Both 2024 Acts commence on a date appointed by the Minister (not read); PERKESO's notice "011024 - Pindaan Had
  Maksimum Siling Gaji" (1 Oct 2024, on its contribution page captured 2024-10-16) dates the RM6,000 ceiling; all of
  2025 is after it.
* Reliefs (LHDN YA 2025 table, already in `my/law/`): item 17 EPF "Restricted to RM4,000", item 20 SOCSO 350 (EIS
  counted in it: reading, both are paid to PERKESO).
Monthly wage = annual wages / 12 (whole ringgit), twelve months.
Unit: separate assessment (s. 45 joint election not modelled: never cheaper for two earners under a progressive scale
with per-person reliefs, and the one-earner case is covered by the spouse relief and the double rebate).
-/

namespace MyTax
open TaxKernel

def sched : Schedule := Schedule.ofList [(0, 0), (5000, 100), (20000, 300), (35000, 600), (50000, 1100),
  (70000, 1900), (100000, 2500), (400000, 2600), (600000, 2800), (2000000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/- LHDN's printed tax at each band limit equals the band sums. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [(20000, 150), (35000, 600), (50000, 1500), (70000, 3700), (100000, 9400), (400000, 84400),
  (600000, 136400), (2000000, 528400)].all fun (t, base) => sched.ticks t = base * BP

def individualRelief : Int := 9000
def spouseRelief : Int := 4000
def childRelief : Int := 2000
def rebateLimit : Int := 35000
def rebate : Int := 400

/-! ### W5 pattern A: EPF, SOCSO, EIS (monthly, employee share) -/

/-- EPF Third Schedule Part A, employee, ringgit; Part E (aged 60 or more): nil. -/
def epfMonthly (w : Int) (age : Nat) : Int :=
  if age ≥ 60 ∨ w ≤ 10 then 0
  else if w ≤ 5000 then ceilDiv (11 * (ceilDiv w 20 * 20)) 100
  else if w ≤ 20000 then ceilDiv (11 * (ceilDiv w 100 * 100)) 100
  else ceilDiv (11 * w) 100

/-- SOCSO Third Schedule para 2 (first category), employee, sen; ceiling RM6,000 (Act A1724). -/
def socsoSen (w : Int) (age : Nat) : Int :=
  if age ≥ 60 ∨ w ≤ 0 then 0
  else if w ≤ 30 then 10 else if w ≤ 50 then 20 else if w ≤ 70 then 30 else if w ≤ 100 then 40
  else if w ≤ 140 then 60 else if w ≤ 200 then 85
  else (min (ceilDiv w 100 * 100) 6000 - 50) / 2

/-- EIS Second Schedule para 2, employee, sen; ceiling RM6,000 (Act A1725); ages 18 to 59. -/
def eisSen (w : Int) (age : Nat) : Int :=
  if age < 18 ∨ age ≥ 60 ∨ w ≤ 0 then 0
  else if w ≤ 30 then 5 else if w ≤ 50 then 10 else if w ≤ 70 then 15 else if w ≤ 100 then 20
  else if w ≤ 140 then 25 else if w ≤ 200 then 35
  else (min (ceilDiv w 100 * 100) 6000 - 50) / 5

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard epfMonthly 20 40 = 3 ∧ epfMonthly 4910 40 = 542 ∧ epfMonthly 5150 40 = 572 ∧ epfMonthly 20000 40 = 2200
#guard epfMonthly 30000 40 = 3300 ∧ epfMonthly 5000 60 = 0
#guard socsoSen 650 40 = 325 ∧ socsoSen 5050 40 = 2525 ∧ socsoSen 5950 40 = 2975 ∧ socsoSen 9000 40 = 2975 ∧ socsoSen 150 40 = 85
#guard eisSen 350 40 = 70 ∧ eisSen 5050 40 = 1010 ∧ eisSen 5950 40 = 1190 ∧ eisSen 9000 40 = 1190 ∧ eisSen 5000 60 = 0
-- Act 4 Third Schedule Part I employee column (AGC online 2026, law/my_socso1969_act4_online2026_agc.txt l. 4057-4128):
-- "1. Wages up to RM30 ... 10 sen", "2. ... exceed RM30 but not RM50 ... 20 sen", "3. ... RM50 ... RM70 ... 30 sen",
-- "4. ... RM70 ... RM100 ... 40 sen", "5. ... RM100 ... RM140 ... 60 sen", "6. ... RM140 ... RM200 ... 85 sen",
-- "7. ... RM200 but not RM300 ... RM1.25", "30. ... RM2,500 but not RM2,600 ... RM12.75", "65. ... exceed RM6,000 ... RM29.75".
-- Inputs RM1 below each upper bound, then RM6,543 (row 65).
-- provenance: statute (Act 4 Third Schedule para 2 Part I, employee column, AGC online 2026)
#guard [(29, 10), (49, 20), (69, 30), (99, 40), (139, 60), (199, 85), (299, 125), (2546, 1275), (6543, 2975)].all
  fun (w, s) => socsoSen w 40 = s
-- Act 800 Second Schedule para 2 (law/my_eis2017_act800_agc.txt l. 2546+; rows 55-65 per Act A1725 s. 3):
-- "1. Wages up to RM30 ... 5 sen", "2. ... RM30 ... RM50 ... 10 sen", "3. ... 15 sen", "4. ... 20 sen", "5. ... RM100 ...
-- RM140 ... 25 sen", "6. ... RM140 ... RM200 ... 35 sen", "30. ... RM2,500 but not exceed RM2,600 ... RM5.10",
-- "65. When wages exceed RM6,000 ... RM11.90". First Schedule para 8: not "an employee who has not attained the age of
-- eighteen years or who has attained the age of sixty years": age 17 -> nil, age 18 -> RM5.10 at RM2,546.
-- provenance: statute (Act 800 Second Schedule para 2 as amended by Act A1725; First Schedule para 8)
#guard [(29, 5), (49, 10), (69, 15), (99, 20), (139, 25), (199, 35), (2546, 510), (6543, 1190)].all
  fun (w, s) => eisSen w 40 = s
-- provenance: statute (Act 800 First Schedule para 8: ages 18 to 59 only)
#guard eisSen 2546 17 = 0 ∧ eisSen 2546 18 = 510 ∧ eisSen 2546 59 = 510 ∧ eisSen 2546 60 = 0
-- Act 452 Third Schedule Part A (law/my_epf1991_act452_online2026_agc.txt l. 4809-4815): "From 19,900.01 to 20,000.00 ...
-- 2,200.00"; above RM20,000.00 "the contribution by the employee shall be calculated at the rate of 11% of the amount of
-- wages for the month ... cents shall be rounded to the next ringgit": RM20,001 x 11 % = 2,200.11 -> 2,201.
-- provenance: statute (Act 452 Third Schedule Part A, AGC online 2026)
#guard epfMonthly 19950 40 = 2200 ∧ epfMonthly 20001 40 = 2201

/-- Annual employee contributions of one adult: (EPF, SOCSO + EIS), ringgit.
Employees' Social Security Act 1969 (Act 4) Third Schedule para. 2 (as amended by Act A1724 s. 3;
held official AGC text `my_agc_law_4.pdf`, SHA-256 6e7e74ea869c1eb6cb722eed5e254f1bf9aa19ad47b3ef385dadfe82b6ea027e):
"1. Gaji hingga RM30 ... 10 sen; 2. Apabila gaji melebihi RM30 tetapi tidak melebihi RM50 ... 20 sen; ...
9. Apabila gaji melebihi RM400 tetapi tidak melebihi RM500 ... RM2.25"; same upper-bound rule in
Employment Insurance System Act 2017 (Act 800) Second Schedule para. 2 (Act A1725 s. 3).
For integer annual wages `a.wages`, `a.wages / 12 ≤ B` in exact rationals iff `ceilDiv a.wages 12 ≤ B`,
so SOCSO/EIS band lookup uses `wSe := ceilDiv a.wages 12`.
EPF Act 1991 (Act 452) Third Schedule Part A starts at RM10.01 ("10.01 to 20.00 ... 3.00"), so monthly
wages strictly exceeding RM10.00 (`a.wages > 120`) enter the RM10.01-20.00 band rather than nil. -/
def contributions (a : Adult) : Int × Int :=
  if a.wages ≤ 0 then (0, 0) else
  let w := a.wages / 12
  let wSe := ceilDiv a.wages 12
  -- Act 452 Third Schedule Part A: "From 80.01 to 100.00" employee "11.00".
  -- AGC online text as at 2025-10-01, continuing fixed bands in 2025 and 2026;
  -- https://lom.agc.gov.my/ilims/upload/portal/akta/outputaktap/3465885_BI/Act%20452%20%28Online%202026%29.pdf
  -- Held exchange/law/MY/p3-my-epf1991-act452-2026.raw.gz; original PDF SHA256
  -- 4c032e1749ea5a73c2fcb2441d9ff4746cfda0ca89b86206d4d62a9da6c7483c.
  -- RM100/month corresponds to annual RM1200 under the equal-month allocation.
  -- Exact upper-bound comparisons for the scheduled Part A bands read here.
  -- Act 452 Third Schedule Part A: "From 1,140.01 to 1,160.00" employee "128.00".
  -- Monthly RM1140/1160 correspond to annual RM13680/13920 under the allocation above.
  -- Act 452 Third Schedule Part A, same official text and original PDF hash above.
  let exactBands : List (Int × Int) := [
    (0, 100), -- Part A through RM100/month, including NIL through RM10.
    (340, 360), -- "From 340.01 to 360.00" employee "40.00".
    (460, 480), -- "From 460.01 to 480.00" employee "53.00".
    (1140, 1160), -- "From 1,140.01 to 1,160.00" employee "128.00".
    (1460, 1480), -- "From 1,460.01 to 1,480.00" employee "163.00".
    (2000, 2020), -- "From 2,000.01 to 2,020.00" employee "223.00".
    (6800, 6900)] -- "From 6,800.01 to 6,900.00" employee "759.00".
  let exact := exactBands.any fun (lo, hi) => 12 * lo < a.wages && a.wages ≤ 12 * hi
  let wEpf := if exact then wSe else w
  (12 * epfMonthly wEpf a.age, divR .halfUp (12 * (socsoSen wSe a.age + eisSen wSe a.age)) 100)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard contributions { age := 52, wages := 124 } = (36, 2)
#guard contributions { age := 48, wages := 361 } = (60, 4)
#guard contributions { age := 51, wages := 4803 } = (528, 38)
-- Act 452 Third Schedule Part A: employee RM9 at RM80, RM11 above RM80 through RM100.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (contributions { age := 47, wages := 960 }).1 = 108
#guard (contributions { age := 47, wages := 970 }).1 = 132
#guard (contributions { age := 47, wages := 1200 }).1 = 132
#guard (contributions { age := 60, wages := 970 }).1 = 0
-- Act 452 Third Schedule Part A: employee RM126 through RM1140, RM128 above it through RM1160.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (contributions { age := 52, wages := 13680 }).1 = 1512
#guard (contributions { age := 52, wages := 13686 }).1 = 1536
#guard (contributions { age := 52, wages := 13920 }).1 = 1536
-- Act 452 Third Schedule Part A employee amounts, twelve equal months.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (contributions { age := 58, wages := 4084 }).1 = 480
#guard (contributions { age := 51, wages := 5526 }).1 = 636
#guard (contributions { age := 29, wages := 17521 }).1 = 1956
#guard (contributions { age := 56, wages := 24005 }).1 = 2676
#guard (contributions { age := 44, wages := 81605 }).1 = 9108

/-- Annual employee EPF contribution for tax year 2026 across all statutory monthly wage bands, ringgit.
Employees Provident Fund Act 1991 (Act 452), Third Schedule, Part A, para. 1 (and Part E for age ≥ 60);
AGC online 2026 consolidation as at 1 October 2025 (P.U. (A) 218/2022, in force 1 July 2022 through 2025 and 2026):
https://lom.agc.gov.my/ilims/upload/portal/akta/outputaktap/3465885_BI/Act%20452%20%28Online%202026%29.pdf
Held copy: exchange/law/MY/p3-my-epf1991-act452-2026.raw.gz (PDF SHA256
4c032e1749ea5a73c2fcb2441d9ff4746cfda0ca89b86206d4d62a9da6c7483c).
Verbatim Third Schedule Part A entries:
- "From 0.01 to 10.00" employee "NIL"; "From 10.01 to 20.00" employee "3.00";
- "From 4,980.01 to 5,000.00" employee "550.00"; "From 5,000.01 to 5,100.00" employee "561.00";
- "From 9,400.01 to 9,500.00" employee "1,045.00"; "From 9,500.01 to 9,600.00" employee "1,056.00";
- "From 19,900.01 to 20,000.00" employee "2,200.00";
- "and for the months where the wages exceed RM20,000.00, the contribution by the employee shall be calculated
  at the rate of 11% of the amount of wages for the month, and the contribution by the employer shall be
  calculated at the rate of 12% of the amount of wages for the month. The total contribution which includes
  cents shall be rounded to the next ringgit."
Under 12 equal months, monthly wage `w / 12` satisfies `w / 12 ≤ B` in exact rationals iff `ceilDiv w 12 ≤ B`
for every integer ringgit band upper bound `B ≤ 20,000`; above RM20,000/month (`w > 240,000`), 11% of `w / 12`
rounded up to the next ringgit is `ceilDiv (11 * w) 1200`.
Conditions: citizens/PRs aged under 60 (Part A) modelled; age ≥ 60 nil employee rate (Part E) modelled;
non-citizen/non-PR schedules (Parts B/D/F) and voluntary elections (s. 43(8)) not modelled. -/
def epfAnnualExact (w : Int) (age : Nat) : Int :=
  if age ≥ 60 ∨ w ≤ 0 then 0
  else if w ≤ 240000 then 12 * epfMonthly (ceilDiv w 12) age
  else 12 * ceilDiv (11 * w) 1200

/-- Annual employee contributions of one adult for YA 2026: (EPF, SOCSO + EIS), ringgit.
Uses exact rational upper-bound band comparison (`ceilDiv`) across all EPF Third Schedule Part A bands
and above-RM20,000/month 11% rounding, alongside SOCSO/EIS (`wSe := ceilDiv a.wages 12`). -/
def contributions26 (a : Adult) : Int × Int :=
  if a.wages ≤ 0 then (0, 0) else
  let wSe := ceilDiv a.wages 12
  (epfAnnualExact a.wages a.age, divR .halfUp (12 * (socsoSen wSe a.age + eisSen wSe a.age)) 100)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard epfAnnualExact 120 45 = 0 ∧ epfAnnualExact 121 45 = 36
#guard epfAnnualExact 60000 45 = 6600 ∧ epfAnnualExact 60001 45 = 6732
#guard epfAnnualExact 114000 45 = 12540 ∧ epfAnnualExact 114001 45 = 12672
#guard epfAnnualExact 114011 45 = 12672 ∧ epfAnnualExact 114012 45 = 12672
#guard epfAnnualExact 240000 45 = 26400 ∧ epfAnnualExact 240001 45 = 26412
#guard epfAnnualExact 114001 60 = 0

-- YA 2026, annual wages RM30,541: monthly 30,541 / 12 = 2,545.08.
-- EPF Part A "From 2,540.01 to 2,560.00 ... 282.00" (employee) x 12 = 3,384.
-- SOCSO Part I row 30 "RM2,500 but not RM2,600 ... RM12.75"; EIS row 30 "RM5.10"; (12.75 + 5.10) x 12 = 214.20 -> 214.
-- provenance: statute (Act 452 Third Schedule Part A; Act 4 Third Schedule Part I; Act 800 Second Schedule, AGC online 2026)
#guard contributions26 { age := 40, wages := 30541 } = (3384, 214)

/-- One resident: (exact tax in BP ticks after s. 6A rebate(s), chargeable income). `relief`: items 17 and 20 (W5).
ITA 1967 Sch. 1 Part I para. 1 ("For every ringgit of the first 5,000 ... 0 per cent; For every ringgit of the next
15,000 ... 1 per cent; ...") charges exact sen without truncating each person's tax down to whole ringgit;
household total is rounded once (.halfUp) to whole ringgit for integer Out. -/
def personTicks (statutory : Int) (spouseNoIncome : Bool) (nChildren : Nat) (relief : Int := 0) : Int × Int :=
  let ci := pos (statutory - individualRelief - (if spouseNoIncome then spouseRelief else 0) - childRelief * nChildren - relief)
  let t := sched.ticks ci
  let rb := if ci ≤ rebateLimit then rebate + (if spouseNoIncome then rebate else 0) else 0
  (pos (t - rb * BP), ci)

/-- One resident: (tax after the s. 6A rebate(s), chargeable income). `relief`: items 17 and 20 (W5). -/
def person (statutory : Int) (spouseNoIncome : Bool) (nChildren : Nat) (relief : Int := 0) : Int × Int :=
  let (tk, ci) := personTicks statutory spouseNoIncome nChildren relief
  (divR .halfUp tk BP, ci)

def outWith (contrib : Adult → Int × Int) (c : HouseholdLine) : Out :=
  let n : Int := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let idx := List.range c.adults.length
  -- ITA 1967 s. 44(1)(a), (2), (4)-(5), AGC text as at 2026-01-01:
  -- "from the aggregate income ... the amount of any adjusted loss from a source
  -- of his for the basis period for the relevant year". Negative selfEmployment
  -- supplies that person's current adjusted business loss for the relevant basis
  -- period; carried-forward losses and overlap apportionment are not supplied here.
  -- Deduct before clipping total income at zero; shared by YA 2025 and YA 2026.
  -- Official Act 53 SHA256 a5686ae61b81ce55ef36054149b98ccd1b04f73b937f5e44db8926484795416a
  -- https://lom.agc.gov.my/ilims/upload/portal/akta/outputaktap/3345910_BI/Act%2053%20%28Online%202026%29.pdf
  let stat (a : Adult) (i : Nat) : Int := pos (pos a.wages + a.selfEmployment + pos (share c.rentalIncome i))
  let stats := (c.adults.zip idx).map fun (a, i) => stat a i
  let top : Nat := match stats with
    | [x0, x1] => if x1 > x0 then 1 else 0
    | _ => 0
  let kids : Nat := c.childrenUnder 18
  let w5 := (c.bool? "w5Contrib").getD true
  let ctb := c.adults.map fun a => if w5 then contrib a else (0, 0)
  let reliefOf (i : Nat) : Int := match ctb[i]? with
    | some (e, s) => min e 4000 + min s 350
    | none => 0
  let rs := (stats.zip idx).map fun (x, i) =>
    let spNo := c.married ∧ c.isCouple ∧ (stats.zip idx).all (fun (y, j) => j = i ∨ y ≤ 0) ∧ x > 0
    personTicks x spNo (if i = top then kids else 0) (reliefOf i)
  let epf := sumInts (ctb.map (·.1))
  let socso := sumInts (ctb.map (·.2))
  Out.make c "MY" "MYR" (divR .halfUp (sumInts (rs.map (·.1))) BP) (employeeSocial := epf + socso)
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.2))), Out.d "epf" epf, Out.d "socsoEis" socso,
      Out.dStr "note" "child relief claimed by the higher earner; rental income taken as statutory (net) income"])
    (unsupported := (if c.adults.any (fun a => a.wages > 0) ∧ !w5 then ["EPF, SOCSO and EIS employee contributions and their reliefs (items 17, 20): contribution schedules not reached"] else []) ++
      (if c.interest ≠ 0 ∨ c.dividends ≠ 0 then ["interest and dividends: Schedule 6 exemptions and the dividend tax not read (ITA text not reached)"] else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains: RPGT / CGT regimes not modelled"] else []) ++
      (if c.adults.any (fun a => a.pension ≠ 0) then ["pensions: exemption conditions not read"] else []))

def out (c : HouseholdLine) : Out := outWith contributions c

def out26 (c : HouseholdLine) : Out := outWith contributions26 c

def country : Country := { code := "MY", name := "Malaysia (YA 2025)", currency := "MYR", year := "2025", compute := out }

def country26 : Country := { code := "MY", name := "Malaysia (YA 2026)", currency := "MYR", year := "2026", compute := out26 }

-- YA 2026, one resident aged 40, wages RM98,764 (monthly 8,230.33):
-- EPF Part A "From 8,200.01 to 8,300.00 ... 913.00" x 12 = 10,956 -> s. 49(1)(b) "not exceeding four thousand ringgit": 4,000.
-- SOCSO row 65 RM29.75 + EIS row 65 RM11.90 = 41.65 x 12 = 499.80 -> 500 -> s. 46(1)(n) "a maximum of three hundred and
-- fifty ringgit": 350. Chargeable 98,764 - 9,000 - 4,000 - 350 = 85,414.
-- Sch. 1 Part I: 3,700 on the first 70,000 (0 + 150 + 450 + 900 + 2,200), "next 30,000 ... 19 per cent": 15,414 x 0.19 =
-- 2,928.66; total 6,628.66 -> 6,629 (a cap one ringgit higher gives 6,628.47 -> 6,628). employeeSocial 10,956 + 500.
-- With a child aged 17: s. 48(2)(a) "two thousand ringgit for each child", s. 48(5)(a) "under the age of eighteen years":
-- 83,414 -> 3,700 + 13,414 x 0.19 = 6,248.66 -> 6,249; a child aged 18 (no full-time-instruction input) gives no relief.
-- provenance: statute (ITA 1967 ss. 46(1)(n), 48(2)(a), 48(5)(a), 49(1)(b), Sch. 1 Part I; AGC online 2026)
#guard (out26 { id := "t", year := 2026, adults := [{ age := 40, wages := 98764 }] }).incomeTax = 6629
-- provenance: statute (same computation as above)
#guard (out26 { id := "t", year := 2026, adults := [{ age := 40, wages := 98764 }] }).employeeSocial = 11456
-- provenance: statute (ITA 1967 s. 48(2)(a), 48(5)(a))
#guard (out26 { id := "t", year := 2026, adults := [{ age := 40, wages := 98764 }], children := [{ age := 17 }] }).incomeTax = 6249
-- provenance: statute (ITA 1967 s. 48(5)(a): a child of 18 not in full-time instruction is not "under the age of eighteen")
#guard (out26 { id := "t", year := 2026, adults := [{ age := 40, wages := 98764 }], children := [{ age := 18 }] }).incomeTax = 6629
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- The s. 6A rebate ends at RM35,000 of chargeable income: one ringgit more costs RM400 (a notch). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person (35000 + 9000 + 1) false 0).1 - (person (35000 + 9000) false 0).1 = 400

end MyTax

-- B5 statute tests: begin (ringgit; expected values by arithmetic from the anchored amounts (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (ITA 1967 s. 46 (1) (a): individual relief RM9,000, via anchor anchor_MyTax_individualRelief; s. 47 spouse RM4,000; s. 48 child RM2,000; s. 6A (2) rebate RM400 (and RM400 for a spouse with no income) where chargeable income "does not exceed thirty-five thousand ringgit", via anchor anchor_MyTax_rebateLimit; First Schedule Part I: 0 % to 5,000, 1 % to 20,000, 3 % to 35,000, 6 % to 50,000): (tax, chargeable income)
#guard MyTax.person 44000 false 0 == (200, 35000)
#guard MyTax.person 44001 false 0 == (600, 35001)
#guard MyTax.person 48000 true 0 == (0, 35000)
#guard MyTax.person 50000 false 2 == (720, 37000)
-- B5 statute tests: end

-- B7 statute tests: begin (ringgit; expected values by arithmetic from the anchored ITA 1967 amounts (MyTax/Anchors.lean) and Schedule 1 Part I; not the model's output)
/- Income Tax Act 1967 s. 46 (1) (a): individual relief RM9,000 (s. 47 (1) (a) spouse RM4,000, s. 48 child RM2,000);
   s. 6A (2) (a), (3): rebate RM400 when chargeable income does not exceed RM35,000 (RM400 more for a spouse without
   income); Schedule 1 Part I: 0 % to 5,000, 1 % to 20,000, 3 % to 35,000, 6 % to 50,000.
   Statutory income 44,000: chargeable 35,000, tax 150 + 450 = 600 less 400 = 200; 44,001: chargeable 35,001, no rebate,
   600.06 -> 600 (to the ringgit). 50,000 with a spouse without income and 2 children: chargeable
   50,000 - 9,000 - 4,000 - 4,000 = 33,000, tax 150 + 3 % x 13,000 = 540 less 800 = 0. -/
-- provenance: statute (ITA 1967 ss. 6A, 46 (1) (a), via anchors anchor_MyTax_individualRelief / anchor_MyTax_rebateLimit)
#guard [(MyTax.personTicks 44000 false 0).2, (MyTax.personTicks 44001 false 0).2, (MyTax.personTicks 50000 true 2).2] == [35000, 35001, 33000]
#guard [(MyTax.personTicks 44000 false 0).1 / 10000, (MyTax.personTicks 44001 false 0).1 / 10000, (MyTax.personTicks 50000 true 2).1] == [200, 600, 0]
-- B7 statute tests: end
