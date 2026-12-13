import TaxKernel.Global.Master

/-!
# UkGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace UkGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1100 CGT on disposals" -/
def fam1100CgtOnDisposals : FamilyId := ⟨"UkGlobal.fam1100CgtOnDisposals"⟩

/-- the family printed as "1100 capital income (incomes[] records, stacked on the 1.x model)" -/
def fam1100CapitalIncomeIncomesRecordsStacke : FamilyId := ⟨"UkGlobal.fam1100CapitalIncomeIncomesRecordsStacke"⟩

/-- the family printed as "1200 Corporation tax" -/
def fam1200CorporationTax : FamilyId := ⟨"UkGlobal.fam1200CorporationTax"⟩

/-- the family printed as "2200/3000 employer contributions" -/
def fam22003000EmployerContributions : FamilyId := ⟨"UkGlobal.fam22003000EmployerContributions"⟩

/-- the family printed as "4100 council tax and business rates" -/
def fam4100CouncilTaxAndBusinessRates : FamilyId := ⟨"UkGlobal.fam4100CouncilTaxAndBusinessRates"⟩

/-- the family printed as "4300 inheritance tax" -/
def fam4300InheritanceTax : FamilyId := ⟨"UkGlobal.fam4300InheritanceTax"⟩

/-- the family printed as "4400 transfer duties" -/
def fam4400TransferDuties : FamilyId := ⟨"UkGlobal.fam4400TransferDuties"⟩

/-- the family printed as "5121 hydrocarbon oil duty" -/
def fam5121HydrocarbonOilDuty : FamilyId := ⟨"UkGlobal.fam5121HydrocarbonOilDuty"⟩

/-- the family printed as "5111 VAT, 5121 tobacco and alcohol duty" -/
def fam5111Vat5121TobaccoAndAlcoholDuty : FamilyId := ⟨"UkGlobal.fam5111Vat5121TobaccoAndAlcoholDuty"⟩

end UkGlobal.FamilyIds
