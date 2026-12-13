import TaxKernel.Global.Master

/-!
# TdGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The CorpRegime record sets it (every CIT maker passes it on, kernel K3); the picking rule tests `c.isId <constant>`, never the text of `c.tax` or the default event "year". Never printed.
-/

namespace TdGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Impôt sur les sociétés" -/
def ImpotSurLesSocietes : ChargeId := ⟨"TdGlobal.ImpotSurLesSocietes"⟩

end TdGlobal.ChargeIds
