import TaxKernel.Global.Master

/-!
# XkGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace XkGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1200 Tatimi në të ardhurat e korporatave" -/
def fam1200TatimiNeTeArdhuratEKorporatave : FamilyId := ⟨"XkGlobal.fam1200TatimiNeTeArdhuratEKorporatave"⟩

/-- the family printed as "5200 Taksa rrugore dhe ekologjike e automjeteve (reviewer F2)" -/
def fam5200TaksaRrugoreDheEkologjikeEAutomje : FamilyId := ⟨"XkGlobal.fam5200TaksaRrugoreDheEkologjikeEAutomje"⟩

end XkGlobal.FamilyIds
