import TaxKernel.Global.Master

/-!
# BfGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace BfGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "4300 Droits de mutation à titre gratuit (successions and gifts, tariff by bands per degree)" -/
def fam4300DroitsDeMutationATitreGratuitSucc : FamilyId := ⟨"BfGlobal.fam4300DroitsDeMutationATitreGratuitSucc"⟩

end BfGlobal.FamilyIds
