import TaxKernel.Global.Master

/-!
# UsGlobal.FamilyIds (L057, reviewer D16 2026-12-12)

The typed identities of the families a later rule of the model picks (`f.id == some <constant>`), never by comparing the
family's printed name. The family's definition sets it; a rewrite `{ f with run := … }` keeps it. Never printed.
-/

namespace UsGlobal.FamilyIds
open TaxKernel.Global

/-- "1200 California corporation franchise tax" (`Corporate.caF`, `CorpX.caF`) -/
def caFranchise : FamilyId := ⟨"UsGlobal.caFranchise"⟩

/-- "4100 property tax (Los Angeles)" (`Transfers.propF`) -/
def laProperty : FamilyId := ⟨"UsGlobal.laProperty"⟩

/-- "4300 federal estate and gift tax" (`Property.estateF`, `Y2026.Property.estateF`) -/
def federalEstate : FamilyId := ⟨"UsGlobal.federalEstate"⟩

/-- "1100 capital income and gains (all disposals) stacked on the 1.x model" (`Capital`, `Y2026.Capital`) -/
def capitalGains : FamilyId := ⟨"UsGlobal.capitalGains"⟩

end UsGlobal.FamilyIds
