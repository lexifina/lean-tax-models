import TaxKernel.Global.Master

/-!
# DeGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace DeGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1200 KSt, SolZ, GewSt" -/
def fam1200KstSolzGewst : FamilyId := ⟨"DeGlobal.fam1200KstSolzGewst"⟩

/-- the family printed as "4300 ErbSt" -/
def fam4300Erbst : FamilyId := ⟨"DeGlobal.fam4300Erbst"⟩

/-- the family printed as "2200/3000 employer contributions" -/
def fam22003000EmployerContributions : FamilyId := ⟨"DeGlobal.fam22003000EmployerContributions"⟩

end DeGlobal.FamilyIds
