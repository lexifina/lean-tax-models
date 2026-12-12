import IlTax.Basic

/-! # Israel: kernel theorems instantiated -/

namespace IlTax
open TaxKernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem exertion_progressive : exertionScale.progressive = true := by decide
theorem other_progressive : otherScale.progressive = true := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem exertion_convex : Convex exertionScale.ticks := Schedule.ticks_convex _ exertion_progressive
theorem exertion_mono : Monotone' exertionScale.ticks := Schedule.ticks_mono_of_progressive _ exertion_progressive
/-- Separate computation for spouses never costs more than one pooled computation (convex scale). -/
theorem separate_ok (a b : Int) : splitting exertionScale.ticks a b ≤ separate exertionScale.ticks a b :=
  splitting_le_separate _ exertion_convex exertion_mono a b
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Above 269.280 NIS the exertion and other scales coincide (s. 121(א) and (ב)). -/
theorem scales_meet : exertionScale.rate 300000 = otherScale.rate 300000 ∧ exertionScale.rate 600000 = otherScale.rate 600000 := by
  decide
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The resident's 2¼ points (s. 34) are worth 6.534 NIS a year, so for every income `x` the exertion scale's tax is
covered by them exactly when `x ≤ 65.340` NIS: 10 % of 65.340 = 6.534, and one shekel more already exceeds it
(the scale is monotone, `exertion_mono`). -/
theorem zero_tax_point (x : Int) :
    exertionScale.ticks x ≤ quartersValue residentQuarters * BP ↔ x ≤ 65340 := by
  have h0 : exertionScale.ticks 65340 = quartersValue residentQuarters * BP := by decide
  have h1 : quartersValue residentQuarters * BP < exertionScale.ticks 65341 := by decide
  constructor
  · intro h
    apply Int.not_lt.mp
    intro hx
    have := exertion_mono 65341 x (by omega)
    omega
  · intro hx
    have := exertion_mono x 65340 hx
    omega
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Unused credit points are lost (kernel `applyCredits_waste`): the credits are non-refundable. -/
theorem credits_waste (t v : Int) (h : t < v) (h0 : 0 ≤ t) : applyCredits t [v] [] = 0 := by
  unfold applyCredits; simp [sumInts, pos]; omega
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- L005 witness: a tax of 5 000 NIS against the resident's 6 534 NIS of points. -/
example := credits_waste 5000 6534 (by decide) (by decide)

end IlTax
