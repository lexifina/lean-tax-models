import TaxKernel.Global.Master

/-!
# MgGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace MgGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "4300 Droits de mutation à titre gratuit" -/
def fam4300DroitsDeMutationATitreGratuit : FamilyId := ⟨"MgGlobal.fam4300DroitsDeMutationATitreGratuit"⟩

/-- the family printed as "4400 Taxe sur les contrats d'assurance (reviewer W1)" -/
def fam4400TaxeSurLesContratsDAssuranceAgent : FamilyId := ⟨"MgGlobal.fam4400TaxeSurLesContratsDAssuranceAgent"⟩

end MgGlobal.FamilyIds
