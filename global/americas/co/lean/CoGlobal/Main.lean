import CoGlobal.BondDiscount
import CoGlobal.ShareLoss
import CoGlobal.SharedWiring
import CoGlobal.Model
import CoGlobal.CxxConcepts
import CoGlobal.Y2026.Model
import CoGlobal.CxeConcepts
import CoGlobal.HouseholdConcepts
import CoGlobal.MF
import CoGlobal.IncomeCharacterConcepts
import CoGlobal.EmployeeContributions
import CoGlobal.EmployerRisk
import CoGlobal.EmployerPayroll
import CoGlobal.CompanyWealth
import CoGlobal.ResidentWealth
import CoGlobal.OrdinaryDisposals
import CoGlobal.CompanyOccasionalGains
import CoGlobal.DomesticDividendWithholding
import CoGlobal.HomeSaleExemption
import CoGlobal.SpousalCashInheritance
import CoGlobal.ExternalCreditInterest
import CoGlobal.DirectForeignTaxCredit
import CoGlobal.Residence
-- statutory corrections (cover/MF): CoGlobal.MF.dated wraps CoGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (CoGlobal.HouseholdConcepts.dated (CoGlobal.CxxConcepts.wrap (CoGlobal.CxeConcepts.wrapD currentMF))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CoGlobal.model args
def currentLegacyMain (args : List String) : IO UInt32 :=
  TaxKernel.worldMain CoGlobal.EmployeeContributions.country args

-- Apply contribution assessment before MF and the concept layers so stacked
-- income and self-employment calculations use the same resident PIT.
def currentMF : TaxKernel.Global.DatedModel :=
  { base := CoGlobal.MF.withMF (CoGlobal.EmployerRisk.wrap (CoGlobal.EmployerPayroll.wrap (CoGlobal.EmployeeContributions.wrap (CoGlobal.Consumption.wrap (CoGlobal.CompanyWealth.wrap (CoGlobal.ResidentWealth.wrap CoGlobal.MF.before.base)))))),
    years := CoGlobal.MF.before.years.map (fun m => CoGlobal.MF.withMF (CoGlobal.EmployerRisk.wrap (CoGlobal.EmployerPayroll.wrap (CoGlobal.EmployeeContributions.wrap (CoGlobal.Consumption.wrap (CoGlobal.CompanyWealth.wrap (CoGlobal.ResidentWealth.wrap m))))))) }

-- residence (G-gfr2c-CO, 2026-11-30): CoGlobal.Residence.dated is the outermost layer (foreign non-resident individual: 20 % withholdings as the tax, ET arts. 6, 245, 406, 408, 592)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain currentLegacyMain (CoGlobal.BondDiscount.dated (CoGlobal.Residence.dated (CoGlobal.ShareLoss.dated (CoGlobal.DirectForeignTaxCredit.dated (CoGlobal.ExternalCreditInterest.dated (CoGlobal.SpousalCashInheritance.dated (CoGlobal.HomeSaleExemption.dated (CoGlobal.DomesticDividendWithholding.dated (CoGlobal.CompanyOccasionalGains.dated (CoGlobal.OrdinaryDisposals.dated (CoGlobal.IncomeCharacterConcepts.dated (CoGlobal.SharedWiring.dated (CoGlobal.HouseholdConcepts.dated (CoGlobal.CxxConcepts.wrap (CoGlobal.CxeConcepts.wrapD currentMF))))))))))))))) args
