import TaxKernel.Global.Master

/-!
# LuGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace LuGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Excise duty on ethyl alcohol" -/
def ExciseDutyOnEthylAlcohol : ChargeId := ⟨"LuGlobal.ExciseDutyOnEthylAlcohol"⟩

/-- the charge printed as "Excise duty on gas oil used as heating fuel (non-business use)" -/
def ExciseDutyOnGasOilUsedAsHeatingFuelNonBu : ChargeId := ⟨"LuGlobal.ExciseDutyOnGasOilUsedAsHeatingFuelNonBu"⟩

/-- L057 (reviewer D16 2026-12-12): the charge printed as "Excise duty on cigarettes" (the 2025 excise rate, carried to the 2026
rules by `ExciseRule.ofRate`, and the 2025 cumulative `cigaretteCharges`) -/
def ExciseDutyOnCigarettes : ChargeId := ⟨"LuGlobal.ExciseDutyOnCigarettes"⟩

end LuGlobal.ChargeIds
