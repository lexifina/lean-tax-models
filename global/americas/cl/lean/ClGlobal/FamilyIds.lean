import TaxKernel.Global.Master

/-!
# ClGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace ClGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1100 mayor valor" -/
def fam1100MayorValor : FamilyId := ⟨"ClGlobal.fam1100MayorValor"⟩

/-- the family printed as "1200 primera categoría, impuesto adicional" -/
def fam1200PrimeraCategoriaImpuestoAdicional : FamilyId := ⟨"ClGlobal.fam1200PrimeraCategoriaImpuestoAdicional"⟩

end ClGlobal.FamilyIds
