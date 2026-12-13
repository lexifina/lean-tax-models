import VaTax.Basic

namespace VaTax
open TaxKernel

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- No household pays income tax. -/
theorem no_income_tax (c : HouseholdLine) : (out c).incomeTax = 0 := rfl

end VaTax
