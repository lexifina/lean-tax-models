import TaxKernel.Global.Master

/-!
# MxGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace MxGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1200 Impuesto sobre la renta (personas morales)" -/
def fam1200ImpuestoSobreLaRentaPersonasMoral : FamilyId := ⟨"MxGlobal.fam1200ImpuestoSobreLaRentaPersonasMoral"⟩

end MxGlobal.FamilyIds
