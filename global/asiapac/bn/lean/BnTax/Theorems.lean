import BnTax.Basic

/-! # Brunei: statements about the model (no `sorry`) -/

namespace BnTax
open TaxKernel
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem incomeTax_zero (c : Canon) : (out c).incomeTax = 0 := rfl

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- s. 10(2): no ceiling: a salary ten times higher pays ten times more. -/
theorem spk_no_ceiling : spk.amount 2400000 = 10 * spk.amount 240000 := by decide
/-- Ten more dollars of wages at 10 000 dollars cost 85 cents: 8.5 % (s. 10(2) flat rate, without ceiling or floor in
the model; checked at this wage). -/
theorem spk_marginal : spk.ticks 1000010 - spk.ticks 1000000 = 850 * 10 := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard spk.amount 24000 = 2040
#guard spk.amount 200 = 17

end BnTax
