import TaxKernel.Global.Master

/-!
# MxGlobal.ChargeIds (L057, reviewer D13 2026-12-12; restored by D17)

The typed identities of the charges a later rule of the model picks. The making record (`MxGlobal.Consumption.linesX`, `chargeId := some <constant>`) sets it; the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace MxGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "IEPS (bebidas alcohólicas)" -/
def IEPSBebidasAlcoholicas : ChargeId := ⟨"MxGlobal.IEPSBebidasAlcoholicas"⟩

/-- the charge printed as "IEPS (cerveza)" -/
def IEPSCerveza : ChargeId := ⟨"MxGlobal.IEPSCerveza"⟩

/-- the charge printed as "IEPS (vino)" -/
def IEPSVino : ChargeId := ⟨"MxGlobal.IEPSVino"⟩

end MxGlobal.ChargeIds
