import TaxKernel.Global.Master

/-!
# SeGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace SeGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Statlig inkomstskatt för juridiska personer" -/
def StatligInkomstskattForJuridiskaPersoner : ChargeId := ⟨"SeGlobal.StatligInkomstskattForJuridiskaPersoner"⟩

end SeGlobal.ChargeIds
