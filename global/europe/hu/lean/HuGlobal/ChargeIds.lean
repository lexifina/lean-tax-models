import TaxKernel.Global.Master

/-!
# HuGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace HuGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Társasági adó" -/
def TarsasagiAdo : ChargeId := ⟨"HuGlobal.TarsasagiAdo"⟩

/-- the charge printed as "Excise duty on cigarettes" -/
def ExciseDutyOnCigarettes : ChargeId := ⟨"HuGlobal.ExciseDutyOnCigarettes"⟩

end HuGlobal.ChargeIds
