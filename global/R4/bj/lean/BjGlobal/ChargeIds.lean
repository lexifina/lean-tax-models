import TaxKernel.Global.Master

/-!
# BjGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace BjGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Impôt sur les sociétés" -/
def ImpotSurLesSocietes : ChargeId := ⟨"BjGlobal.ImpotSurLesSocietes"⟩

/-- the charge printed as "IRCM sur les plus-values d'actions" (CGI art. 86 1), 5 %) -/
def IrcmPlusValuesActions : ChargeId := ⟨"BjGlobal.IrcmPlusValuesActions"⟩

end BjGlobal.ChargeIds
