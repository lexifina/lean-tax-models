import TaxKernel.Global.Master

/-!
# NiGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace NiGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "5121 Impuesto Selectivo al Consumo (reviewer F2)" -/
def fam5121ImpuestoSelectivoAlConsumoAgentF2 : FamilyId := ⟨"NiGlobal.fam5121ImpuestoSelectivoAlConsumoAgentF2"⟩

end NiGlobal.FamilyIds
