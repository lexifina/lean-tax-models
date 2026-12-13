import TaxKernel.Global.Master

/-!
# KzGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace KzGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "4100 земельный налог юридических лиц (2026)" -/
def fam41002026 : FamilyId := ⟨"KzGlobal.fam41002026"⟩

/-- the family printed as "4100 налог на имущество юридических лиц (2026)" -/
def fam410020262 : FamilyId := ⟨"KzGlobal.fam410020262"⟩

/-- the family printed as "5200 плата за негативное воздействие на окружающую среду (2026)" -/
def fam52002026 : FamilyId := ⟨"KzGlobal.fam52002026"⟩

end KzGlobal.FamilyIds
