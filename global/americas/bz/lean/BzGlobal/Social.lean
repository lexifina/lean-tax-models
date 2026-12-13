import BzGlobal.Pit

/-!
# Belize 2025: employer Social Security contributions (2200)

Source: Social Security (Collection of Contributions) Regulations (Cap. 44, subsidiary), reg. 6 (1) and the Schedule,
Table 2 "RATES OF WEEKLY CONTRIBUTIONS PAYABLE BY EMPLOYED PERSON AND EMPLOYER FOR THE PERIOD JANUARY 6, 2020 UNTIL THE
DECLARATION OF THE PERIOD OF TABLE 3" (S.I. 184 of 2020), the 1.x builder's copy of the record as in force on 2025-06-30
(`world/B13-caribbean/bz/law/gl_ss_collection_sched.txt`). The 1.x model charges the employed person's column of the same
Table 2 (no notice declaring the Table 3 period was found for 2020-2026). Reg. 6 (1): the contribution "payable by the
employer, shall be the amounts set out in columns 2, 3, and 4 of the respective tables ... which corresponds to the
actual weekly earnings". Grade B (a third-party consolidation of the official Schedule).
Employer's weekly contribution by actual weekly earnings (lower bound of the band): under $70 $4.02; $70 $6.58; $110
$9.51; $140 $10.86; $180 $12.66; $220 $14.46; $260 $16.26; $300 $18.06; $340 $19.81; $380 $21.46; $420 $23.00; $460 and
over $24.42 (kept for reference).
In force in 2026: Schedule Table 3 "FOR THE PERIOD DECLARED BY THE MINISTER" (law/mirror_sub44_2_schedule.md), in force
from 4 Apr 2022 per the Social Security Board (law/ssb_2019_contribution_reform_2026-12-13.txt: "Apr. 4, 2022 – Onwards
... 10% ... $520/wk"; law/ssb_contributions_2026-12-13.txt: "Under $70.00 ... $4.47 for the Employer Portion").
Employer column (2): under $70 $4.47; $70 $7.31; $110 $10.56; $140 $12.06; $180 $14.06; $220 $16.06; $260 $18.06;
$300 $20.06; $340 $22.02; $380 $23.85; $420 $25.55; $460 $27.14; $500 and over $28.60.
Aged 65 and over: Social Security (persons aged 65 and over) Order (sub. 44/12/2, law/mirror_sub44_12_2.md) and SSB
Contributions page: "A contribution of $2.60 is payable by the employer for employees who are 65 years and older. There
is no deduction from the earnings". Wages are read as paid evenly over 52 weeks.
-/

namespace BzGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon BzGlobal

/-- Table 2: (lower bound of actual weekly earnings in cents, employer's weekly contribution in cents). -/
def empTable2 : List (Int × Int) :=
  [(0, 402), (7000, 658), (11000, 951), (14000, 1086), (18000, 1266), (22000, 1446), (26000, 1626), (30000, 1806),
   (34000, 1981), (38000, 2146), (42000, 2300), (46000, 2442)]

/-- Table 3 (in force from 4 Apr 2022): (lower bound of actual weekly earnings in cents, employer's weekly contribution
in cents), Schedule column (2). -/
def empTable3 : List (Int × Int) :=
  [(0, 447), (7000, 731), (11000, 1056), (14000, 1206), (18000, 1406), (22000, 1606), (26000, 1806), (30000, 2006),
   (34000, 2202), (38000, 2385), (42000, 2555), (46000, 2714), (50000, 2860)]

/-- Employer's weekly contribution (cents) for an employee aged 65 and over: "$2.60 ... by the employer". -/
def emp65Week : Int := 260

def empWeek (wc : Int) : Int := if wc ≤ 0 then 0 else empTable3.foldl (fun acc r => if wc ≥ r.1 then r.2 else acc) 0

/-- Annual employer contribution (dollars) on an annual wage paid evenly over 52 weeks. -/
def empAnnual (w : Int) : Int := divR .down (52 * empWeek (divR .down (pos w * 100) 52)) 100

/-- Annual employer contribution (dollars) for an employee aged 65 and over with wages: 52 x $2.60, rounded down. -/
def emp65Annual (w : Int) : Int := if w > 0 then divR .down (52 * emp65Week) 100 else 0

def ssStatute : String := "Social Security (Collection of Contributions) Regulations reg. 6 (1), Schedule Table 3 (in force 4 Apr 2022), employer column; persons aged 65 and over Order: $2.60 a week"

def sscF : Family :=
  { name := "2200 Social Security employer (Table 2)", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then
        [charge .sscEmployer "Social Security (employer)" g.company.payroll id (fun _ => payrollAmount empAnnual g.company)
          (event := "payroll") (level := .social) (bearer := .entity) (statute := ssStatute)]
      else
        (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
          charge .sscEmployer "Social Security (employer)" a.wages id (if a.age ≥ 65 then emp65Annual else empAnnual) (event := s!"adult {i + 1}")
            (level := .social) (bearer := .employer) (statute := ssStatute) }

def families : List Family := [sscF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "employer Social Security by the Table 3 weekly bands ($2.60 a week at 65 and over); wages read as paid evenly over 52 weeks"

/- Table 3 employer column (2) at each band edge (cents a week). -/
-- provenance: statute (SS (Collection of Contributions) Regs Schedule Table 3, law/mirror_sub44_2_schedule.md; in force 4 Apr 2022 per law/ssb_2019_contribution_reform_2026-12-13.txt)
#guard empWeek 0 == 0
#guard empWeek 6999 == 447
#guard empWeek 7000 == 731
#guard empWeek 10999 == 731
#guard empWeek 11000 == 1056
#guard empWeek 14000 == 1206
#guard empWeek 18000 == 1406
#guard empWeek 22000 == 1606
#guard empWeek 26000 == 1806
#guard empWeek 30000 == 2006
#guard empWeek 34000 == 2202
#guard empWeek 38000 == 2385
#guard empWeek 42000 == 2555
#guard empWeek 46000 == 2714
#guard empWeek 49999 == 2714
#guard empWeek 50000 == 2860
/- Annual: 52,000 -> 100,000 c a week -> $28.60 -> 52 x 2,860 = 148,720 c -> 1,487 (down).
5,200 -> 10,000 c -> band $70 -> $7.31 -> 52 x 731 = 38,012 c -> 380. 12,345 -> 23,740 c -> band $220 -> $16.06 ->
52 x 1,606 = 83,512 c -> 835. Aged 65+: 52 x 260 = 13,520 c -> 135. -/
-- provenance: statute (Schedule Table 3; Order sub. 44/12/2 $2.60 by the employer; arithmetic above)
#guard empAnnual 52000 == 1487
#guard empAnnual 5200 == 380
#guard empAnnual 12345 == 835
#guard empAnnual 0 == 0
#guard emp65Annual 52000 == 135
#guard emp65Annual 0 == 0

end BzGlobal.Social
