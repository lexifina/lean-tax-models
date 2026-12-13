import TaxKernel.Global.Master

/-!
# CoGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace CoGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1200 Impuesto sobre la renta (personas jurídicas)" -/
def fam1200ImpuestoSobreLaRentaPersonasJurid : FamilyId := ⟨"CoGlobal.fam1200ImpuestoSobreLaRentaPersonasJurid"⟩

/-- the family printed as "2200 employer pension and health contributions" -/
def fam2200EmployerPensionAndHealthContribut : FamilyId := ⟨"CoGlobal.fam2200EmployerPensionAndHealthContribut"⟩

/-- the family printed as "3000 aportes parafiscales (Caja, SENA, ICBF)" -/
def fam3000AportesParafiscalesCajaSenaIcbf : FamilyId := ⟨"CoGlobal.fam3000AportesParafiscalesCajaSenaIcbf"⟩

/-- the family printed as "4200 impuesto al patrimonio" -/
def fam4200ImpuestoAlPatrimonio : FamilyId := ⟨"CoGlobal.fam4200ImpuestoAlPatrimonio"⟩

/-- the family printed as "4300 Ganancia ocasional (herencias, legados y donaciones) (reviewer F1)" -/
def fam4300GananciaOcasionalHerenciasLegados : FamilyId := ⟨"CoGlobal.fam4300GananciaOcasionalHerenciasLegados"⟩

/-- the family printed as "1100 ganancias ocasionales (ET arts. 300, 311-1, 314)" -/
def fam1100GananciasOcasionales : FamilyId := ⟨"CoGlobal.fam1100GananciasOcasionales"⟩

end CoGlobal.FamilyIds
