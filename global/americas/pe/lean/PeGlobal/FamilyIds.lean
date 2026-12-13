import TaxKernel.Global.Master

/-!
# PeGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace PeGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1100 rentas de segunda categoría: ganancias de capital (LIR arts. 2, 36, 52-A)" -/
def fam1100RentasDeSegundaCategoriaGanancias : FamilyId := ⟨"PeGlobal.fam1100RentasDeSegundaCategoriaGanancias"⟩

/-- the family printed as "1200 Impuesto a la renta (tercera categoría)" -/
def fam1200ImpuestoALaRentaTerceraCategoria : FamilyId := ⟨"PeGlobal.fam1200ImpuestoALaRentaTerceraCategoria"⟩

/-- the family printed as "5200 Impuesto al Patrimonio Vehicular" (2025 Property.vehF and the 2026 Y2026.Property family) -/
def fam5200ImpuestoAlPatrimonioVehicular : FamilyId := ⟨"PeGlobal.fam5200ImpuestoAlPatrimonioVehicular"⟩

end PeGlobal.FamilyIds
