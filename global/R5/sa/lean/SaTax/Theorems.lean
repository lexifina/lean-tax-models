import SaTax.Basic

/-! # Saudi Arabia: statements about the model (no `sorry`) -/

namespace SaTax
open TaxKernel
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem incomeTax_zero (c : HouseholdLine) : (out c).incomeTax = 0 := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem annuities_above_ceiling {x : Int} (h : 540000 ≤ x) : annuities.ticks x = 900 * 540000 := by
  have := Contribution.ticks_above_ceiling annuities (by decide) h
    (by simp [annuities, Contribution.flatCapped, ceiling]; omega)
  rw [this]; decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annuities.amount 120000 = 10800
#guard annuities.amount 600000 = 48600

end SaTax
