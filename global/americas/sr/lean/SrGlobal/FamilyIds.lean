import TaxKernel.Global.Master

/-!
# SrGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace SrGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "4100 Huurwaardebelasting (reviewer F1)" -/
def fam4100HuurwaardebelastingAgentF1 : FamilyId := ⟨"SrGlobal.fam4100HuurwaardebelastingAgentF1"⟩

end SrGlobal.FamilyIds
