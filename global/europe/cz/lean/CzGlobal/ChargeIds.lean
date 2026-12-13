import TaxKernel.Global.Master

/-!
# CzGlobal.ChargeIds (L057, reviewer D17 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it
(`Social.contribs`, `Y2026.Social.contribs`, carried to `charge` as `chargeId`); the picking rule tests
`c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace CzGlobal.ChargeIds
open TaxKernel.Global

/-- the employer social-security premium, printed "Pojistné na sociální zabezpečení (zaměstnavatel)"
(`Social.c0`, `Y2026.Social.c0`; read by `EmployerMonthly.replace`) -/
def ErSocialSecurity : ChargeId := ⟨"CzGlobal.ErSocialSecurity"⟩

end CzGlobal.ChargeIds
