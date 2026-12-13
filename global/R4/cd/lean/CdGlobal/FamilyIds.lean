import TaxKernel.Global.Master

/-!
# CdGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace CdGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1200 Impôt professionnel sur les bénéfices" -/
def fam1200ImpotProfessionnelSurLesBenefices : FamilyId := ⟨"CdGlobal.fam1200ImpotProfessionnelSurLesBenefices"⟩

end CdGlobal.FamilyIds
