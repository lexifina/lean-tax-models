import TaxKernel.Global.Master

/-!
# SbGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace SbGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1100 Withholding on resident dividends and interest (Income Tax Act Cap. 123 ss. 36, 36B) (reviewer Y3)" -/
def fam1100WithholdingOnResidentDividendsAnd : FamilyId := ⟨"SbGlobal.fam1100WithholdingOnResidentDividendsAnd"⟩

end SbGlobal.FamilyIds
