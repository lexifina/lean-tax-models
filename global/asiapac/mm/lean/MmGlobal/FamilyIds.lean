import TaxKernel.Global.Master

/-!
# MmGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace MmGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "2200 employer social contributions" -/
def fam2200EmployerSocialContributions : FamilyId := ⟨"MmGlobal.fam2200EmployerSocialContributions"⟩

/-- the family printed as "5112 Commercial tax; 5121 specific goods tax" -/
def fam5112CommercialTax5121SpecificGoodsTax : FamilyId := ⟨"MmGlobal.fam5112CommercialTax5121SpecificGoodsTax"⟩

end MmGlobal.FamilyIds
