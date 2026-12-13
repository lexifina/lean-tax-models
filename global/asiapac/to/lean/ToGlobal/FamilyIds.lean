import TaxKernel.Global.Master

/-!
# ToGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace ToGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1200 corporate income tax and withholding" -/
def fam1200CorporateIncomeTaxAndWithholding : FamilyId := ⟨"ToGlobal.fam1200CorporateIncomeTaxAndWithholding"⟩

/-- the family printed as "5121 Excise tax" -/
def fam5121ExciseTax : FamilyId := ⟨"ToGlobal.fam5121ExciseTax"⟩

end ToGlobal.FamilyIds
