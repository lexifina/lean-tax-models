import TaxKernel.Global.Master

/-!
# TrGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace TrGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "4400 tapu harcı, 4100 emlak vergisi" -/
def fam4400TapuHarc4100EmlakVergisi : FamilyId := ⟨"TrGlobal.fam4400TapuHarc4100EmlakVergisi"⟩

end TrGlobal.FamilyIds
