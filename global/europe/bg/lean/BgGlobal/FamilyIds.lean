import TaxKernel.Global.Master

/-!
# BgGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace BgGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1200 Корпоративен данък" -/
def fam1200 : FamilyId := ⟨"BgGlobal.fam1200"⟩

end BgGlobal.FamilyIds
