import TaxKernel.Global.Master

/-!
# FrGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace FrGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "2200/3000 employer contributions" -/
def fam22003000EmployerContributions : FamilyId := ⟨"FrGlobal.fam22003000EmployerContributions"⟩

/-- the family printed as "4300 droits de mutation à titre gratuit" -/
def fam4300DroitsDeMutationATitreGratuit : FamilyId := ⟨"FrGlobal.fam4300DroitsDeMutationATitreGratuit"⟩

/-- the family printed as "1100 Plus-values mobilières (PFU + prélèvements sociaux) (reviewer F2)" -/
def fam1100PlusValuesMobilieresPfuPrelevemen : FamilyId := ⟨"FrGlobal.fam1100PlusValuesMobilieresPfuPrelevemen"⟩

/-- the family printed as "5111 TVA" -/
def fam5111Tva : FamilyId := ⟨"FrGlobal.fam5111Tva"⟩

end FrGlobal.FamilyIds
