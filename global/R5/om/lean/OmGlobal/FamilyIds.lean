import TaxKernel.Global.Master

/-!
# OmGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace OmGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "4400 رسوم تسجيل التصرفات العقارية" -/
def fam4400 : FamilyId := ⟨"OmGlobal.fam4400"⟩

end OmGlobal.FamilyIds
