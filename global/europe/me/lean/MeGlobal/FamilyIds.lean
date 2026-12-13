import TaxKernel.Global.Master

/-!
# MeGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace MeGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "5200 Porez na upotrebu putnickih motornih vozila (reviewer G3)" -/
def fam5200PorezNaUpotrebuPutnickihMotornihV : FamilyId := ⟨"MeGlobal.fam5200PorezNaUpotrebuPutnickihMotornihV"⟩

/-- the family printed as "6000 Porez na kafu (coffee tax) (reviewer W1)" -/
def fam6000PorezNaKafuCoffeeTaxAgentW1 : FamilyId := ⟨"MeGlobal.fam6000PorezNaKafuCoffeeTaxAgentW1"⟩

end MeGlobal.FamilyIds
