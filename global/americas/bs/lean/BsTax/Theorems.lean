import BsTax.Basic

/-! # The Bahamas: statements about the model (no `sorry`) -/

namespace BsTax
open TaxKernel
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem incomeTax_zero (c : HouseholdLine) : (out c).incomeTax = 0 := rfl

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- The 2024 regulations split the 1.5-point increase equally: the employee's rate is 4.65 %. -/
theorem rate_2025 : rate = 390 + 150 / 2 := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ni.amount 20000 = 930
#guard ni.amount 31200 = 1450

end BsTax
