import TaxKernel.Global.Master

/-!
# AuGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace AuGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1200 corporate income tax and withholding" -/
def fam1200CorporateIncomeTaxAndWithholding : FamilyId := ⟨"AuGlobal.fam1200CorporateIncomeTaxAndWithholding"⟩

/-- the family printed as "cross-border and time concepts (CXX)" -/
def crossBorderAndTimeConceptsCxx : FamilyId := ⟨"AuGlobal.crossBorderAndTimeConceptsCxx"⟩

end AuGlobal.FamilyIds
