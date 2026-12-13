import TaxKernel.Global.Master

/-!
# PgGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace PgGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1100 Withholding on resident individuals' dividends and interest (reviewer Y3)" -/
def fam1100WithholdingOnResidentIndividualsD : FamilyId := ⟨"PgGlobal.fam1100WithholdingOnResidentIndividualsD"⟩

end PgGlobal.FamilyIds
