import TaxKernel.World

/-!
# Belize: income tax of a resident employed individual and Social Security contributions, basis year 2025

Sources (Global law corpus `belize/national/acts`: Laws of Belize Revised Edition 2020 + Acts 2021-2026 as enacted;
files in `bz/law/`):
* Income and Business Tax Act Cap. 55 (Rev. Ed. 2020) as amended by the Income and Business Tax (Amendment) Act 2024
  (No. 40 of 2024, assented 11 December 2024; s. 34: "This Act shall come into force on the 1st day of January, 2025").
  - new s. 6(2): "no tax shall be charged upon the chargeable income of any person other than an employed person";
    s. 6(3): "the tax on the chargeable income of every employed person ... shall be charged at the rate of
    twenty-five per centum of the chargeable income".
  - new s. 16(1): "there shall be allowed a basic deduction in the case of an employed individual whose total income in
    a basis year from all sources exceeds twenty-nine thousand dollars ---- $20,000.00, Provided that in the case of an
    employed individual whose total income ... exceeds twenty-nine thousand dollars but does not exceed thirty two
    thousand dollars, a tax credit equivalent to the sum of two thousand two hundred fifty dollars ($2,250.00) less
    seventy five percent of the difference between total income and twenty-nine thousand dollars ($29,000.00)";
    s. 16(2): "Any employed individual ... whose total income in a basis year from all sources is less than twenty nine
    thousand dollars shall not be chargeable to tax in that year" (FINDINGS: exactly 29,000 is in neither clause).
  - s. 16(5) (Rev. Ed.): "all income, whether exempt from tax or not, shall be included as gross income".
  - s. 19(1), (3)(a) (Rev. Ed.): a married woman's income "shall ... be deemed to be the income of the husband" unless
    "she and her husband so jointly elect" separate assessment (election; default separate, input `bzJoint`).
  - s. 20 (5 % final tax on time-deposit interest) repealed by Act 40 of 2024 s. 5; s. 8(1)(m) exempts "any interest
    paid on savings where the investment does not constitute the ordinary business".
* Social Security (Collection of Contributions) Regulations (Cap. 44, Rev. Ed. 2020, agm.gov.bz PDF) reg. 6(1): the
  employed person's contribution is "the amounts set out in columns 2, 3, and 4 of the respective tables in the
  Schedule"; reg. 6(4): "The Minister shall, by Notice published in the Gazette, declare the period for Table 3".
  Schedule Table 2, "PERIOD JANUARY 6, 2020 UNTIL THE DECLARATION OF THE PERIOD OF TABLE 3" (kept below for reference);
  Table 3 "FOR THE PERIOD DECLARED BY THE MINISTER" applies in 2026: Social Security Board, 2019 Contribution Reform page
  (law/ssb_2019_contribution_reform_2026-12-13.txt): "Apr. 4, 2022 – Onwards ... 10% ... $520/wk" and "it was announced
  to become effective Monday, April 4, 2022"; Contributions page: "Under $70.00 ... $1.03 for the Employee portion and
  $4.47 for the Employer Portion". Table 3 employed person's column (3) by actual weekly earnings (lower bounds of
  column (1): under $70, $70, $110, $140, $180, $220, $260, $300, $340, $380, $420, $460, "$500.00 – OVER").
  Reg. 6(3) and the Order sub. 44/12/2: no employee contribution at 65 and over.
-/

namespace BzTax
open TaxKernel

/-- Table 2 (lower bound of actual weekly earnings in cents, employed person's weekly contribution in cents). -/
def ssTable2 : List (Int × Int) :=
  [(0, 93), (7000, 152), (11000, 219), (14000, 354), (18000, 534), (22000, 714), (26000, 894), (30000, 1074),
   (34000, 1259), (38000, 1454), (42000, 1660), (46000, 1878)]

/-- Table 3 (in force from 4 Apr 2022): (lower bound of actual weekly earnings in cents, employed person's weekly
contribution in cents), Schedule column (3): $1.03 $1.69 $2.44 $3.94 $5.94 $7.94 $9.94 $11.94 $13.98 $16.15 $18.45
$20.86 $23.40. -/
def ssTable3 : List (Int × Int) :=
  [(0, 103), (7000, 169), (11000, 244), (14000, 394), (18000, 594), (22000, 794), (26000, 994), (30000, 1194),
   (34000, 1398), (38000, 1615), (42000, 1845), (46000, 2086), (50000, 2340)]

def ssWeek (wc : Int) : Int := if wc ≤ 0 then 0 else ssTable3.foldl (fun acc r => if wc ≥ r.1 then r.2 else acc) 0

def weeks : Int := 52

/-- s. 16 as replaced by Act 40 of 2024: (basic deduction, tax credit in cents, chargeable?) for total income `ti`. -/
def chargeable (ti : Int) : Bool := ti ≥ 29000
def basicDeduction (ti : Int) : Int := if ti > 29000 then 20000 else 0
def creditCents (ti : Int) : Int := if ti > 29000 && ti ≤ 32000 then pos (225000 - 75 * (ti - 29000)) else 0

/-- Tax in cents on an employed individual's total income `ti` (whole dollars). -/
def taxCents (ti : Int) : Int :=
  if chargeable ti then pos (25 * pos (ti - basicDeduction ti) - creditCents ti) else 0

structure Person where
  ss : Int
  ti : Int
  tax : Int

def person (a : Adult) (extra : Int) : Person :=
  let w := pos a.wages
  let wc := divR .down (w * 100) weeks
  let ss := if a.age < 65 then weeks * ssWeek wc else 0
  let ti := w + extra
  { ss := ss, ti := ti, tax := taxCents ti }

def out (c : HouseholdLine) : Out :=
  let joint := c.bool? "bzJoint" == some true && c.married && c.isCouple
  let ps : List Person :=
    if joint then
      match c.adults with
      | [a, b] =>
        let pa := person a (pos b.wages)
        let pb := person b 0
        [pa, { pb with ti := 0, tax := 0 }]
      | _ => c.adults.map (fun a => person a 0)
    else c.adults.map (fun a => person a 0)
  let unsup :=
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["self-employment: business tax on receipts (Part XI, s. 6(2)) not modelled"] else []) ++
    (if c.dividends ≠ 0 || c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then ["dividends, rents and gains not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions (largely exempt, s. 8(1)(q)) not modelled"] else []) ++
    []
  Out.make c "BZ" "BZD" (divR .halfUp (sumInts (ps.map (·.tax))) 100)
    (employeeSocial := divR .halfUp (sumInts (ps.map (·.ss))) 100)
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (fun p => pos (p.ti - basicDeduction p.ti)))),
      Out.dBool "jointAssessment" joint,
      Out.dStr "note" "Act 40 of 2024 (from 1 Jan 2025): 25 % on total income less 20,000 above 29,000, phase-in credit 29,000-32,000; savings interest exempt (s. 8(1)(m)); SS Collection Regs Table 3 weekly (52 weeks; in force from 4 Apr 2022)"])
    (unsupported := unsup ++ ["wages assumed paid evenly over 52 weeks (Social Security is weekly)", "employed status assumed for wage earners (s. 6(3))"])

def country : Country := { code := "BZ", name := "Belize (Income and Business Tax Act Cap. 55 as amended 2024)", currency := "BZD", year := "2025", compute := out }

/- s. 16 phase-in: at 29,001 tax = 25 % x 9,001 - (2,250 - 0.75) = 1.00; at 32,000 = 3,000; 100 % marginal rate between. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxCents 28999 = 0
#guard taxCents 29000 = 725000       -- F1: exactly 29,000 is chargeable with no basic deduction
#guard taxCents 29001 = 100
#guard taxCents 32000 = 300000
#guard taxCents 32001 = 300025
#guard taxCents 30000 = 100000       -- 2,500 - (2,250 - 750) = 1,000: 100 % of the excess over 29,000
/- Table 3 employed person's column (3) at each band edge: under $70 $1.03; $70 $1.69; $110 $2.44; $140 $3.94;
$180 $5.94; $220 $7.94; $260 $9.94; $300 $11.94; $340 $13.98; $380 $16.15; $420 $18.45; $460 $20.86; $500 and over $23.40. -/
-- provenance: statute (SS (Collection of Contributions) Regs Schedule Table 3, law/mirror_sub44_2_schedule.md; in force 4 Apr 2022 per law/ssb_2019_contribution_reform_2026-12-13.txt)
#guard ssWeek 0 = 0
#guard ssWeek 1 = 103
#guard ssWeek 6999 = 103
#guard ssWeek 7000 = 169
#guard ssWeek 10999 = 169
#guard ssWeek 11000 = 244
#guard ssWeek 13999 = 244
#guard ssWeek 14000 = 394
#guard ssWeek 18000 = 594
#guard ssWeek 22000 = 794
#guard ssWeek 26000 = 994
#guard ssWeek 30000 = 1194
#guard ssWeek 34000 = 1398
#guard ssWeek 38000 = 1615
#guard ssWeek 42000 = 1845
#guard ssWeek 46000 = 2086
#guard ssWeek 49999 = 2086
#guard ssWeek 50000 = 2340
#guard ssWeek 1000000 = 2340
/- Annual: wages 52,000 -> 5,200,000 c / 52 = 100,000 c a week -> top band $23.40 -> 52 x 2,340 = 121,680 c.
Wages 12,345 -> 1,234,500 / 52 = 23,740 c (down) -> band $220 -> $7.94 -> 52 x 794 = 41,288 c.
Age 65 and over: reg. 6(3) / Order sub. 44/12/2 "There is no deduction from the earnings" -> 0. -/
-- provenance: statute (Schedule Table 3; reg. 6(3); arithmetic above; weeks = 52 per reg. 6(1) weekly contributions)
#guard (person { age := 64, wages := 52000 } 0).ss = 121680
#guard (person { age := 40, wages := 12345 } 0).ss = 41288
#guard (person { age := 65, wages := 52000 } 0).ss = 0
/- s. 16 at 31,999: 25 % x 11,999 = 2,999.75; credit 2,250 - 0.75 x 2,999 = 0.75; tax 2,999.00. -/
-- provenance: statute (Act 40 of 2024 s. 16 as replaced; law/bz_act40_2024_adj4.txt)
#guard taxCents 31999 = 299900
/- Whole return, one employee aged 40, wages 40,123: tax 25 % x (40,123 - 20,000) = 5,030.75 -> 5,031 (half up);
SS 4,012,300 c / 52 = 77,159 c a week -> top band $23.40 -> 52 x 23.40 = 1,216.80 -> 1,217. -/
-- provenance: statute (Act 40 of 2024 s. 16; SS Regs Schedule Table 3; arithmetic above)
#guard (out { id := "t", adults := [{ age := 40, wages := 40123 }] }).incomeTax = 5031
#guard (out { id := "t", adults := [{ age := 40, wages := 40123 }] }).employeeSocial = 1217

end BzTax
