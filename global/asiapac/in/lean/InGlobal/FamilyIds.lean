import TaxKernel.Global.Master

/-!
# InGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace InGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1100 capital gains on listed equity (s. 111A, 112A)" -/
def fam1100CapitalGainsOnListedEquityS111A11 : FamilyId := ⟨"InGlobal.fam1100CapitalGainsOnListedEquityS111A11"⟩

/-- the family printed as "1200 corporate income tax and withholding" -/
def fam1200CorporateIncomeTaxAndWithholding : FamilyId := ⟨"InGlobal.fam1200CorporateIncomeTaxAndWithholding"⟩

end InGlobal.FamilyIds
