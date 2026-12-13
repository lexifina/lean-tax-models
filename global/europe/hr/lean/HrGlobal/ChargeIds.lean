import TaxKernel.Global.Master

/-!
# HrGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace HrGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Excise duty on gas oil used as heating fuel (non-business use)" -/
def ExciseDutyOnGasOilUsedAsHeatingFuelNonBu : ChargeId := ⟨"HrGlobal.ExciseDutyOnGasOilUsedAsHeatingFuelNonBu"⟩

/-- the charge printed as "Excise duty on gas oil used as propellant" -/
def ExciseDutyOnGasOilUsedAsPropellant : ChargeId := ⟨"HrGlobal.ExciseDutyOnGasOilUsedAsPropellant"⟩

/-- the charge printed as "Excise duty on unleaded petrol" -/
def ExciseDutyOnUnleadedPetrol : ChargeId := ⟨"HrGlobal.ExciseDutyOnUnleadedPetrol"⟩

end HrGlobal.ChargeIds
