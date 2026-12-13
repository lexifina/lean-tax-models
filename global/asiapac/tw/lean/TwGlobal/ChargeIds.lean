import TaxKernel.Global.Master

/-!
# TwGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace TwGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "菸品健康福利捐 (紙菸)" -/
def tax : ChargeId := ⟨"TwGlobal.tax"⟩

/-- the charge printed as "遺產稅" -/
def EstateTax : ChargeId := ⟨"TwGlobal.EstateTax"⟩

end TwGlobal.ChargeIds
