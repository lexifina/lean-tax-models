import TaxKernel.Global.Master

/-!
# DzGlobal.ChargeIds (L057, reviewer D16 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it
(`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which
stays the printed label. Never printed.
-/

namespace DzGlobal.ChargeIds
open TaxKernel.Global

/-- the resident's final (libératoire) withholding on dividends, printed "IRG retenue libératoire sur les dividendes
(15 %)" (2025) or "(10 %)" (2026) (`Capital`, the household dividend charge of a resident household) -/
def DividendFinalWhtResident : ChargeId := ⟨"DzGlobal.DividendFinalWhtResident"⟩

end DzGlobal.ChargeIds
