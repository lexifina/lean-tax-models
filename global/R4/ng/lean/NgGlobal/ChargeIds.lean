import TaxKernel.Global.Master

/-!
# NgGlobal.ChargeIds (L057, reviewer D14 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule (record or maker call) that makes the charge sets it; the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace NgGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Police Trust Fund levy (0.005 % of net profit)" -/
def PoliceTrustFundLevy : ChargeId := ⟨"NgGlobal.PoliceTrustFundLevy"⟩

end NgGlobal.ChargeIds
