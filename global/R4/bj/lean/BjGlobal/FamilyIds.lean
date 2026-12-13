import TaxKernel.Global.Master

/-!
# BjGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace BjGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1100 IRCM on dividends (10 %)" -/
def fam1100IrcmOnDividends10 : FamilyId := ⟨"BjGlobal.fam1100IrcmOnDividends10"⟩

end BjGlobal.FamilyIds
