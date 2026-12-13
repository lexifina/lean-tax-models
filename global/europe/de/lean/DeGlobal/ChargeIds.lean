import TaxKernel.Global.Master

/-!
# DeGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace DeGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Gewerbesteuer" -/
def Gewerbesteuer : ChargeId := ⟨"DeGlobal.Gewerbesteuer"⟩

end DeGlobal.ChargeIds
