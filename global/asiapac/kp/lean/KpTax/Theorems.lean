import KpTax.Basic

namespace KpTax
open TaxKernel

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Constitution art. 25: no household pays income tax. -/
theorem no_income_tax (c : HouseholdLine) : (out c).incomeTax = 0 := rfl

end KpTax
