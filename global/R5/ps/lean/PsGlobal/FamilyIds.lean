import TaxKernel.Global.Master

/-!
# PsGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace PsGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1100 Income tax on gains (reviewer F2)" -/
def fam1100IncomeTaxOnGainsAgentF2 : FamilyId := ⟨"PsGlobal.fam1100IncomeTaxOnGainsAgentF2"⟩

end PsGlobal.FamilyIds
