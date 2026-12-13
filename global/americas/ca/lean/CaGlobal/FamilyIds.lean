import TaxKernel.Global.Master

/-!
# CaGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace CaGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1100 capital income and gains (all disposals) stacked on the 1.x model" -/
def fam1100CapitalIncomeAndGainsAllDisposals : FamilyId := ⟨"CaGlobal.fam1100CapitalIncomeAndGainsAllDisposals"⟩

/-- the family printed as "1200 federal and Ontario CIT, Part XIII" -/
def fam1200FederalAndOntarioCitPartXiii : FamilyId := ⟨"CaGlobal.fam1200FederalAndOntarioCitPartXiii"⟩

/-- the family printed as "4400 Ontario land transfer tax" -/
def fam4400OntarioLandTransferTax : FamilyId := ⟨"CaGlobal.fam4400OntarioLandTransferTax"⟩

/-- the family printed as "4400 Toronto Municipal Land Transfer Tax" (2025 Transfers.mlttF; 2026 Y2026.Transfers.mlttDated and its versions) -/
def fam4400TorontoMunicipalLandTransferTax : FamilyId := ⟨"CaGlobal.fam4400TorontoMunicipalLandTransferTax"⟩

end CaGlobal.FamilyIds
