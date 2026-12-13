import TaxKernel.Global.Master

/-!
# MyGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace MyGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "2200 employer social contributions" -/
def fam2200EmployerSocialContributions : FamilyId := ⟨"MyGlobal.fam2200EmployerSocialContributions"⟩

/-- the family printed as "5126 Service tax (Act 807)" -/
def fam5126ServiceTaxAct807 : FamilyId := ⟨"MyGlobal.fam5126ServiceTaxAct807"⟩

end MyGlobal.FamilyIds
