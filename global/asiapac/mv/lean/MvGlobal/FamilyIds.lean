import TaxKernel.Global.Master

/-!
# MvGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace MvGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "5121 Import duty on tobacco (reviewer Z2)" -/
def fam5121ImportDutyOnTobaccoAgentZ2 : FamilyId := ⟨"MvGlobal.fam5121ImportDutyOnTobaccoAgentZ2"⟩

end MvGlobal.FamilyIds
