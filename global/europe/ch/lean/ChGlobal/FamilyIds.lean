import TaxKernel.Global.Master

/-!
# ChGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace ChGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "4300 Erbschafts- und Schenkungssteuer (Kanton Zürich)" -/
def fam4300ErbschaftsUndSchenkungssteuerKant : FamilyId := ⟨"ChGlobal.fam4300ErbschaftsUndSchenkungssteuerKant"⟩

end ChGlobal.FamilyIds
