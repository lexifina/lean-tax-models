import TaxKernel.Global.Master

/-!
# AdGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace AdGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "5111 Impost general indirecte (pass 9)" -/
def fam5111ImpostGeneralIndirectePass9 : FamilyId := ⟨"AdGlobal.fam5111ImpostGeneralIndirectePass9"⟩

end AdGlobal.FamilyIds
