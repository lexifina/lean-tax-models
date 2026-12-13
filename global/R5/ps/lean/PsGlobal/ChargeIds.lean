import TaxKernel.Global.Master

/-!
# PsGlobal.ChargeIds (L057, reviewer D14 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule (record or maker call) that makes the charge sets it; the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace PsGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Income tax on gains (investments exempt)" -/
def GainsInvestmentsExempt : ChargeId := ⟨"PsGlobal.GainsInvestmentsExempt"⟩

end PsGlobal.ChargeIds
