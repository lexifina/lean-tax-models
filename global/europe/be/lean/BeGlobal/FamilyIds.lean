import TaxKernel.Global.Master

/-!
# BeGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace BeGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1100 2026 ordinary listed-share financial gain" -/
def fam11002026OrdinaryListedShareFinancialG : FamilyId := ⟨"BeGlobal.fam11002026OrdinaryListedShareFinancialG"⟩

end BeGlobal.FamilyIds
