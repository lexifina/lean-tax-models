import TaxKernel.Global.Master

/-!
# FiGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace FiGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Luovutusvoittovero (pääomatulo) (real estate)" -/
def LuovutusvoittoveroPaaomatuloRealEstate : ChargeId := ⟨"FiGlobal.LuovutusvoittoveroPaaomatuloRealEstate"⟩

/-- the charge printed as "Luovutusvoittovero (pääomatulo) (securities)" -/
def LuovutusvoittoveroPaaomatuloSecurities : ChargeId := ⟨"FiGlobal.LuovutusvoittoveroPaaomatuloSecurities"⟩

/-- the charge printed as "Yhteisön tulovero" -/
def YhteisonTulovero : ChargeId := ⟨"FiGlobal.YhteisonTulovero"⟩

end FiGlobal.ChargeIds
