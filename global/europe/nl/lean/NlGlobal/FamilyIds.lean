import TaxKernel.Global.Master

/-!
# NlGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace NlGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1200 Vennootschapsbelasting" -/
def fam1200Vennootschapsbelasting : FamilyId := ⟨"NlGlobal.fam1200Vennootschapsbelasting"⟩

/-- the family printed as "4300 erfbelasting" -/
def fam4300Erfbelasting : FamilyId := ⟨"NlGlobal.fam4300Erfbelasting"⟩

/-- the family printed as "4400 transfer duties" -/
def fam4400TransferDuties : FamilyId := ⟨"NlGlobal.fam4400TransferDuties"⟩

/-- the family printed as "2200/3000 employer contributions" -/
def fam22003000EmployerContributions : FamilyId := ⟨"NlGlobal.fam22003000EmployerContributions"⟩

end NlGlobal.FamilyIds
