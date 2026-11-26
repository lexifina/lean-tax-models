import UsGlobal.Y2026.Pit.TaxCode.Individual.Household

/-!
# §1(j)(2): the 2025 rate schedules

IRC §1(j)(2)(A)–(D) (as amended by Pub. L. 119-21 §70101) prints four seven-bracket tables ("If taxable income is:
Over X but not over Y — The tax is: $B, plus R% of the excess over X"); §1(j)(3)(B) has the Secretary re-index them
each year. The 2025 tables are Rev. Proc. 2024-40 §2.01, Tables 1–4 (pp. 5–7). Pub. L. 119-21 §70101 made §1(j)
permanent and changed the indexing of the 12%/22% boundaries, but §70101(c) applies those amendments only "to taxable
years beginning after December 31, 2025": **no 2025 bracket changed** (see FINDINGS.md, F1).

Each table is copied in the statute's own shape: a chain of "over X but not over Y" rows, each with the base amount
printed in the Rev. Proc. (in cents, since some are printed with cents, e.g. $1,192.50). Amounts here are *cents*:
the rates are whole percents, so R% of a whole-dollar excess is exactly R cents per dollar. `scheduleTax` rounds to
whole dollars half up, the rule of the Form 1040 instructions ("drop amounts under 50 cents and increase amounts from
50 to 99 cents to the next dollar", 2025 Instructions for Form 1040, "Rounding Off to Whole Dollars").

The surviving-spouse column uses the joint table (§1(j)(2)(A) heading "Married individuals filing joint returns and
surviving spouses").
-/

namespace TaxCode26.Individual.C
open TaxCode26.Individual

/-- A seven-rate table in the shape of §1(j)(2): the tops of the 10%, 12%, 22%, 24%, 32% and 35% rows (`e1`…`e6`,
whole dollars) and the base amount printed on the row that starts at each of them (`b1`…`b6`, cents). -/
structure Sched where
  e1 : Int
  e2 : Int
  e3 : Int
  e4 : Int
  e5 : Int
  e6 : Int
  b1 : Int
  b2 : Int
  b3 : Int
  b4 : Int
  b5 : Int
  b6 : Int
  deriving Repr, DecidableEq

/-- The tax in cents on whole-dollar taxable income `x`, read off the table row by row. Taxable income of zero or
less gives zero (the table's first row "Not over $X: 10% of taxable income" would give a negative tax for a negative
taxable income, which §63 never produces). -/
def Sched.cents (s : Sched) (x : Int) : Int :=
  if x ≤ 0 then 0
  else if x ≤ s.e1 then 10 * x
  else if x ≤ s.e2 then s.b1 + 12 * (x - s.e1)
  else if x ≤ s.e3 then s.b2 + 22 * (x - s.e2)
  else if x ≤ s.e4 then s.b3 + 24 * (x - s.e3)
  else if x ≤ s.e5 then s.b4 + 32 * (x - s.e4)
  else if x ≤ s.e6 then s.b5 + 35 * (x - s.e5)
  else s.b6 + 37 * (x - s.e6)

/-- A table is *well formed* when its rows are in order and each printed base amount is exactly the tax at the top of
the row before (so the schedule has no jump at any bracket edge). -/
def Sched.Ok (s : Sched) : Prop :=
  0 < s.e1 ∧ s.e1 < s.e2 ∧ s.e2 < s.e3 ∧ s.e3 < s.e4 ∧ s.e4 < s.e5 ∧ s.e5 < s.e6 ∧
  s.b1 = 10 * s.e1 ∧ s.b2 = s.b1 + 12 * (s.e2 - s.e1) ∧ s.b3 = s.b2 + 22 * (s.e3 - s.e2) ∧
  s.b4 = s.b3 + 24 * (s.e4 - s.e3) ∧ s.b5 = s.b4 + 32 * (s.e5 - s.e4) ∧ s.b6 = s.b5 + 35 * (s.e6 - s.e5)

instance (s : Sched) : Decidable s.Ok := by unfold Sched.Ok; infer_instance

/-! ## The 2025 tables (Rev. Proc. 2024-40 §2.01) -/

/-- §1(j)(2)(C), unmarried individuals: Rev. Proc. 2024-40 §2.01 Table 3 (p. 6). -/
def single2025 : Sched :=
  -- Y2026: Rev. Proc. 2025-32 4.01 Table 3: 12,400 / 50,400 / 105,700 / 201,775 / 256,225 / 640,600 ($192,979.25 at 640,600)
  ⟨12400, 50400, 105700, 201775, 256225, 640600, 124000, 580000, 1796600, 4102400, 5844800, 19297925⟩

/-- §1(j)(2)(A), married filing jointly and surviving spouses: Rev. Proc. 2024-40 §2.01 Table 1 (p. 5). -/
def mfj2025 : Sched :=
  -- Y2026: Rev. Proc. 2025-32 4.01 Table 1: 24,800 / 100,800 / 211,400 / 403,550 / 512,450 / 768,700
  ⟨24800, 100800, 211400, 403550, 512450, 768700, 248000, 1160000, 3593200, 8204800, 11689600, 20658350⟩

/-- §1(j)(2)(D), married filing separately: Rev. Proc. 2024-40 §2.01 Table 4 (p. 7). -/
def mfs2025 : Sched :=
  -- Y2026: Rev. Proc. 2025-32 4.01 Table 4: 12,400 / 50,400 / 105,700 / 201,775 / 256,225 / 384,350
  ⟨12400, 50400, 105700, 201775, 256225, 384350, 124000, 580000, 1796600, 4102400, 5844800, 10329175⟩

/-- §1(j)(2)(B), heads of households: Rev. Proc. 2024-40 §2.01 Table 2 (pp. 5–6). -/
def hoh2025 : Sched :=
  -- Y2026: Rev. Proc. 2025-32 4.01 Table 2: 17,700 / 67,450 / 105,700 / 201,750 / 256,200 / 640,600
  ⟨17700, 67450, 105700, 201750, 256200, 640600, 177000, 774000, 1615500, 3920700, 5663100, 19117100⟩

/-- The table for each filing status; a qualifying surviving spouse uses the joint table (§1(j)(2)(A), §2(a)). -/
def sched : Filing → Sched
  | .single => single2025
  | .mfj => mfj2025
  | .qss => mfj2025
  | .mfs => mfs2025
  | .hoh => hoh2025

/-- Tax from the rate schedule in cents (exact). -/
def scheduleCents (f : Filing) (ti : Int) : Int := (sched f).cents ti

/-- Tax from the rate schedule in whole dollars, rounded half up as the Form 1040 instructions direct. -/
def scheduleTax (f : Filing) (ti : Int) : Int := roundDollar (scheduleCents f ti) 100

/-! ## Tests: Rev. Proc. 2024-40 row values and the 2025 Tax Computation Worksheet -/

-- Each row's printed base is the tax at the row's start (Rev. Proc. 2024-40 §2.01, Tables 1-4).
/-- The 2025 Tax Computation Worksheet (2025 Instructions for Form 1040, p. 80) for taxable income of $100,000 or more:
taxable income × the row's rate − a printed subtraction amount (in cents). -/
def tcwCents (f : Filing) (x : Int) : Int :=
  match f with
  | .single =>
    if x ≤ 103350 then 22 * x - 508600 else if x ≤ 197300 then 24 * x - 715300
    else if x ≤ 250525 then 32 * x - 2293700 else if x ≤ 626350 then 35 * x - 3045275 else 37 * x - 4297975
  | .mfj | .qss =>
    if x ≤ 206700 then 22 * x - 1017200 else if x ≤ 394600 then 24 * x - 1430600
    else if x ≤ 501050 then 32 * x - 4587400 else if x ≤ 751600 then 35 * x - 6090550 else 37 * x - 7593750
  | .mfs =>
    if x ≤ 103350 then 22 * x - 508600 else if x ≤ 197300 then 24 * x - 715300
    else if x ≤ 250525 then 32 * x - 2293700 else if x ≤ 375800 then 35 * x - 3045275 else 37 * x - 3796875
  | .hoh =>
    if x ≤ 103350 then 22 * x - 682500 else if x ≤ 197300 then 24 * x - 889200
    else if x ≤ 250500 then 32 * x - 2467600 else if x ≤ 626350 then 35 * x - 3219100 else 37 * x - 4471800

/-! ## Properties of every well-formed table -/

/-! ## The 2025 schedules -/

end TaxCode26.Individual.C
