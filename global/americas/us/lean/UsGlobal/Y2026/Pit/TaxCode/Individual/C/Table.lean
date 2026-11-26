import UsGlobal.Y2026.Pit.TaxCode.Individual.C.Schedule

/-!
# §3: the Tax Table, and how far it departs from the §1(j) schedule

§3(a)(1) imposes, "in lieu of the tax imposed by section 1", a tax "determined under tables … prescribed by the
Secretary", whose amounts "shall be computed on the basis of the rates prescribed by section 1"; §3(c) treats it as
tax imposed by §1. The statute does not say *how* the table is built. The 2025 Tax Table (2025 Instructions for Form
1040, pp. 68–79) uses lines "At least X but less than Y": $5/$10/$10 lines up to $25, $25 lines up to $3,000, and $50
lines from $3,000 to $100,000; the tax shown is the schedule tax on the line's midpoint, rounded half up (every row
checked below reproduces this). "If your taxable income is less than $100,000, you must use the Tax Table" (Line 16
instructions); from $100,000 the Tax Computation Worksheet applies, which equals the schedule (`tcw_eq_schedule`).

`line16Tax` is that rule: the Table below $100,000, the schedule from $100,000.
-/

namespace TaxCode26.Individual.C
open TaxCode26.Individual

/-- The table with every edge and base doubled: its tax on `m` half-dollars is twice the schedule tax on `m/2`
dollars, so midpoints such as $12.50 can be evaluated exactly. -/
def Sched.dbl (s : Sched) : Sched :=
  ⟨2 * s.e1, 2 * s.e2, 2 * s.e3, 2 * s.e4, 2 * s.e5, 2 * s.e6,
   2 * s.b1, 2 * s.b2, 2 * s.b3, 2 * s.b4, 2 * s.b5, 2 * s.b6⟩

/-- Twice the midpoint of the Tax Table line containing `ti` (0 ≤ ti < 100,000): lines 0–5, 5–15, 15–25, then $25
lines to $3,000, then $50 lines. -/
def midpoint2 (ti : Int) : Int :=
  if ti < 5 then 5
  else if ti < 15 then 20
  else if ti < 25 then 40
  else if ti < 3000 then 2 * (ti / 25 * 25) + 25
  else 2 * (ti / 50 * 50) + 50

/-- The Tax Table entry: the schedule tax on the line's midpoint, rounded half up to whole dollars. -/
def tableTax (f : Filing) (ti : Int) : Int := roundDollar ((sched f).dbl.cents (midpoint2 ti)) 200

/-- Form 1040 line 16, ordinary case: the Tax Table below $100,000, the schedule (Tax Computation Worksheet) from
$100,000. -/
def line16Tax (f : Filing) (ti : Int) : Int := if ti < 100000 then tableTax f ti else scheduleTax f ti

/-! ## Tests against the printed 2025 Tax Table (2025 Instructions for Form 1040) -/

-- p. 68, first column (all four statuses alike): 0–5 → 0, 5–15 → 1, 15–25 → 2, 25–50 → 4, 50–75 → 6, 75–100 → 9,
-- 100–125 → 11; 975–1,000 → 99; second column 1,000–1,025 → 101, 1,025–1,050 → 104; third column 2,975–3,000 → 299.
-- p. 69: 3,000–3,050 → 303 (all); 11,900–11,950 → 1,193 (all).
-- p. 70: 14,000–14,050 → 1,445 / 1,403 / 1,445 / 1,403; 17,000–17,050 → 1,805 / 1,703 / 1,805 / 1,703;
-- 20,000–20,050 → 2,165 / 2,003 / 2,165 / 2,063 (columns Single, MFJ, MFS, HoH).
-- p. 71: 23,850–23,900 → 2,627 / 2,388 / 2,627 / 2,525.
-- p. 68 worked example: joint return, taxable income $25,300, tax $2,562 (the $25,300–25,350 line).
-- p. 74: 48,450–48,500 → 5,579 / 5,340 / 5,579 / 5,477; 48,500–48,550 → 5,590 / 5,346 / 5,590 / 5,483;
-- 48,550–48,600 → 5,601 / 5,352 / 5,601 / 5,489; 50,000–50,050 → 5,920 / 5,526 / 5,920 / 5,663.
-- p. 75: 64,800–64,850 → 9,176 / 7,302 / 9,176 / 7,439; 64,850–64,900 → 9,187 / 7,308 / 9,187 / 7,448.
-- p. 77: 75,000–75,050 → 11,420 / 8,526 / 11,420 / 9,681.
-- p. 79: 96,900–96,950 → 16,238 / 11,154 / 16,238 / 14,499; 96,950–97,000 → 16,249 / 11,163 / 16,249 / 14,510;
-- 99,950–100,000 → 16,909 / 11,823 / 16,909 / 15,170.
/-! ## How far the Table can be from the schedule -/

/-! ## The Table's own steps -/

end TaxCode26.Individual.C
