import InTax.Basic

namespace InTax
open TaxKernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_mono : Monotone' sched.ticks := Schedule.ticks_mono_of_progressive _ sched_progressive
theorem sched_convex : Convex sched.ticks := Schedule.ticks_convex _ sched_progressive
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem sched_no_jump {x y : Int} (h : x ≤ y) : sched.ticks y - sched.ticks x ≤ sched.maxRate * (y - x) :=
  (Schedule.ticks_lipschitz_of_progressive _ sched_progressive h).2
theorem split_ok (a b : Int) : splitting sched.ticks a b ≤ separate sched.ticks a b :=
  splitting_le_separate _ sched_convex sched_mono a b

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Where the s. 16 (ia) readings part (readings.json IN-1): a salary of ₹1,200,000 under the new regime gives taxable
income ₹1,125,000 with the default 75,000 (the Department's practice) and ₹1,150,000 under the literal fallback to 50,000
(`--sd-literal`); the old regime is the same under both. -/
theorem sd_readings_differ :
    personTI true false { age := 40, salary := 1200000, business := 0, other := 0, c80 := 0 } = 1125000 ∧
    personTI true true { age := 40, salary := 1200000, business := 0, other := 0, c80 := 0 } = 1150000 ∧
    personTI false true { age := 40, salary := 1200000, business := 0, other := 0, c80 := 0 } =
      personTI false false { age := 40, salary := 1200000, business := 0, other := 0, c80 := 0 } := by decide

end InTax
