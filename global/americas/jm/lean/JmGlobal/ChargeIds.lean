import TaxKernel.Global.Master

/-!
# JmGlobal.ChargeIds (L057, reviewer D17 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it
(`WLevy.chargeId`, carried by `G2Wages7.charges`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`,
which stays the printed label. Never printed.
-/

namespace JmGlobal.ChargeIds
open TaxKernel.Global

/-- the self-employed National Insurance Scheme contribution, printed "National Insurance Scheme (self-employed, 6 %)"
(`G2Wages7.levies25`, `levies26`; read by `NisDeduction.nisFor`) -/
def NisSelfEmployed : ChargeId := ⟨"JmGlobal.NisSelfEmployed"⟩

end JmGlobal.ChargeIds
