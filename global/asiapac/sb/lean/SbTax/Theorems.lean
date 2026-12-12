import SbTax.Basic

namespace SbTax
open TaxKernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_mono : Monotone' sched.ticks := Schedule.ticks_mono_of_progressive _ sched_progressive
theorem sched_convex : Convex sched.ticks := Schedule.ticks_convex _ sched_progressive
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem sched_no_jump {x y : Int} (h : x ≤ y) : sched.ticks y - sched.ticks x ≤ sched.maxRate * (y - x) :=
  (Schedule.ticks_lipschitz_of_progressive _ sched_progressive h).2
theorem split_ok (a b : Int) : splitting sched.ticks a b ≤ separate sched.ticks a b :=
  splitting_le_separate _ sched_convex sched_mono a b

-- provenance: independent (the administering authority's worked example and printed bracket bases; IRD 2008 Income
-- Tax Guide, sb/law/sb_ird_income_tax_guide_2008.pdf)
/-- IRD's example (chargeable income $29 000, tax $4 870) and its bracket bases ($1 650 at $15 000, $5 100 at $30 000,
$15 600 at $60 000) hold under the model's default graduated reading; the slab reading gives $6 670 on the same
income, so the authority's figure rules it out (readings.json SB-1). -/
theorem ird_example_29000 :
    divR .down (sched.ticks 29000) BP = 4870 ∧ slabTax 29000 = 6670 ∧
    divR .down (sched.ticks 15000) BP = 1650 ∧ divR .down (sched.ticks 30000) BP = 5100 ∧
    divR .down (sched.ticks 60000) BP = 15600 := by decide

end SbTax
