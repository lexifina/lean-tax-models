import TaxKernel.Global.Master

/-!
# AlGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace AlGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1100 Gains of individuals on shares and property (reviewer G1)" -/
def fam1100GainsOfIndividualsOnSharesAndProp : FamilyId := ⟨"AlGlobal.fam1100GainsOfIndividualsOnSharesAndProp"⟩

end AlGlobal.FamilyIds
