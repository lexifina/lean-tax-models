import TaxKernel.Global.Master

/-!
# KrGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace KrGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1200 corporate income tax and withholding" -/
def fam1200CorporateIncomeTaxAndWithholding : FamilyId := ⟨"KrGlobal.fam1200CorporateIncomeTaxAndWithholding"⟩

/-- the family printed as "4300 상속세·증여세" -/
def fam4300 : FamilyId := ⟨"KrGlobal.fam4300"⟩

/-- the family printed as "4400 취득세" -/
def fam4400 : FamilyId := ⟨"KrGlobal.fam4400"⟩

end KrGlobal.FamilyIds
