import TaxKernel.Global.Master

/-!
# SgGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace SgGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "4400 buyer's stamp duty" -/
def fam4400BuyerSStampDuty : FamilyId := ⟨"SgGlobal.fam4400BuyerSStampDuty"⟩

end SgGlobal.FamilyIds
