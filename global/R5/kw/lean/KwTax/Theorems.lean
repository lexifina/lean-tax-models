import KwTax.Basic

/-! # Kuwait: statements about the model (no `sorry`) -/

namespace KwTax
open TaxKernel
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem incomeTax_zero (c : HouseholdLine) : (out c).incomeTax = 0 := rfl

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Up to 1,500 a month a Kuwaiti employee pays 10.5 %: 5 + 2.5 + 2.5 + 0.5. -/
theorem rate_below_ceiling : person 18000 = 1890 := by decide
/-- Between 1,500 and 2,750 a month the marginal employee rate is 8 % (supplementary 5 % + pension-increase fund 2.5 % + unemployment 0.5 %). -/
theorem marginal_supplementary : person 19000 - person 18000 = 80 := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Above 2,750 a month (33,000 a year) nothing more is due. -/
theorem flat_above : person 33000 = person 100000 := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard person 0 = 0
#guard person 33000 = 1890 + 750 + 375 + 75

end KwTax
