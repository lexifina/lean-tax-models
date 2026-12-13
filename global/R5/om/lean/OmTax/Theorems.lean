import OmTax.Basic

/-! # Oman: statements about the model (no `sorry`) -/

namespace OmTax
open TaxKernel
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem incomeTax_zero (c : HouseholdLine) : (out c).incomeTax = 0 := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem oldAge_above_ceiling {x : Int} (h : 36000 ≤ x) : oldAgeAnnual.ticks x = 750 * 36000 := by
  have := Contribution.ticks_above_ceiling oldAgeAnnual (by decide) h
    (by simp [oldAgeAnnual, Contribution.flatCapped, ceiling]; omega)
  rw [this]; decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- RD 52/2023 arts. 52, 70(2), 116(2): ordinary wage collection rises at 7.5 % + 0.5 %,
including above the pension ceiling; the art. 9 annual-settlement classes use oldAgeAnnual. -/
theorem marginal_above_ceiling :
    (oldAge.amount 50000 + jobSecurity.amount 50000) - (oldAge.amount 40000 + jobSecurity.amount 40000) = 800 := by
  decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard oldAge.amount 12000 = 900
#guard jobSecurity.amount 12000 = 60

end OmTax
