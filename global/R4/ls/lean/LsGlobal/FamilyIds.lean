import TaxKernel.Global.Master

/-!
# LsGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace LsGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "5111 Value added tax" -/
def fam5111ValueAddedTax : FamilyId := ⟨"LsGlobal.fam5111ValueAddedTax"⟩

end LsGlobal.FamilyIds
