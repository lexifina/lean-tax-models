import TaxKernel.Global.Master

/-!
# JpGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace JpGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1100 capital gains" -/
def fam1100CapitalGains : FamilyId := ⟨"JpGlobal.fam1100CapitalGains"⟩

/-- the family printed as "1200 corporate income tax and withholding" -/
def fam1200CorporateIncomeTaxAndWithholding : FamilyId := ⟨"JpGlobal.fam1200CorporateIncomeTaxAndWithholding"⟩

/-- the family printed as "4300 相続税・贈与税" -/
def fam4300 : FamilyId := ⟨"JpGlobal.fam4300"⟩

/-- the family printed as "cross-border and time concepts (CXX)" -/
def crossBorderAndTimeConceptsCxx : FamilyId := ⟨"JpGlobal.crossBorderAndTimeConceptsCxx"⟩

end JpGlobal.FamilyIds
