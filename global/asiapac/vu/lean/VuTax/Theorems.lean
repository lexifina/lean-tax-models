import VuTax.Basic

/-! # Vanuatu: statements about the model (no `sorry`) -/

namespace VuTax
open TaxKernel
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem incomeTax_zero (c : HouseholdLine) : (out c).incomeTax = 0 := rfl

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- s. 25(2) is a floor without phase-in: reaching VT 3,000 a month costs 6 % of the whole floor at once
(kernel `Contribution.floor_notch`). -/
theorem vnpf_notch : vnpf.ticks vnpf.floor - vnpf.ticks (vnpf.floor - 1) = vnpf.sched.ticks (vnpf.base vnpf.floor) :=
  Contribution.floor_notch vnpf
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem vnpf_notch_value : vnpf.amount 36000 - vnpf.amount 35999 = 2160 := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vnpf.amount 1200000 = 72000

end VuTax
