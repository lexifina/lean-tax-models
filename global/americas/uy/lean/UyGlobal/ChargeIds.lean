import TaxKernel.Global.Master

/-!
# UyGlobal.ChargeIds (L057, reviewer D14 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule (record or maker call) that makes the charge sets it; the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace UyGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "IRPF Categoría I: incrementos patrimoniales (12 %)" -/
def IrpfIncrementosPatrimoniales12 : ChargeId := ⟨"UyGlobal.IrpfIncrementosPatrimoniales12"⟩

end UyGlobal.ChargeIds
