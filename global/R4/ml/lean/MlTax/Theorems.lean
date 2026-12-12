import MlTax.Basic

/-! # Mali: kernel theorems instantiated; the two-point reduction's zero band proved -/

namespace MlTax
open TaxKernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide
theorem sched_mono : Monotone' sched.ticks := Schedule.ticks_mono_of_progressive _ sched_progressive
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem sched_convex : Convex sched.ticks := Schedule.ticks_convex _ sched_progressive
theorem split_ok (a b : Int) : splitting sched.ticks a b ≤ separate sched.ticks a b :=
  splitting_le_separate _ sched_convex sched_mono a b

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Art. 10: the barème's band limits are odd numbers (578 400, 1 789 733, 2 384 195, 3 494 130): the tax at the
top-band threshold is 693 219 F (whole francs, rounded down). -/
theorem tax_top_threshold : divR .down (sched.ticks 3494130) BP = 693219 := by decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F1 (art. 12-A, reading): with the two points taken off, a single person pays no ITS up to an income of about
550 000 F (5 % on the excess over 330 000 F is less than 2 % of the income), well above the 330 000 F zero band. -/
theorem two_point_zero : its false 0 550000 = 0 ∧ its false 0 560000 > 0 := by decide

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Where the art. 12-A readings part (readings.json ML-1): above the zero band the `bandRates` reading never gives
less tax, and gives exactly 2 % of 330 000 = 6 600 F more once the tax under both is positive. -/
theorem art12A_readings (married : Bool) (kids income : Int) (hi : zeroBand ≤ income) :
    its married kids income ≤ its married kids income .bandRates ∧
    (0 < its married kids income →
      its married kids income .bandRates = its married kids income + 6600) := by
  have h0 : ¬ income ≤ 0 := by simp [zeroBand] at hi; omega
  have hp : pos (income - zeroBand) = income - zeroBand := pos_of_nonneg (by omega)
  simp only [its, h0, ↓reduceIte, hp, divR, twoPoints, zeroBand, pos, BP] at *
  constructor
  · omega
  · intro h; omega

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- At 1 000 000 F (single, no children) the readings are 6 600 F apart. -/
theorem art12A_at_1m : its false 0 1000000 = 43012 ∧ its false 0 1000000 .bandRates = 49612 := by decide

end MlTax
