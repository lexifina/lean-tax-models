import FiGlobal.ForeignPension
import FiGlobal.FinalInterest
import FiGlobal.VatPrecision
import FiGlobal.LiquidationGain -- EVL51d(2),6b qualified liquidation gain
import FiGlobal.EmployerProfile
import FiGlobal.SecuritiesCost
import FiGlobal.CapitalBands
import FiGlobal.CapitalLosses
import FiGlobal.Model
import FiGlobal.SupplyTaxConcepts
import FiGlobal.ConsumptionTaxConcepts
import FiGlobal.CxxConcepts
import FiGlobal.Y2026.Model
import FiGlobal.CxeConcepts
import FiGlobal.HouseholdConcepts
import FiGlobal.MF
import FiGlobal.ExciseConcepts
import FiGlobal.IncomeCharacterConcepts
import FiGlobal.OwnerLoans
-- statutory corrections (cover/MF): FiGlobal.MF.dated wraps FiGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (FiGlobal.HouseholdConcepts.dated (FiGlobal.CxxConcepts.wrap (FiGlobal.CxeConcepts.wrapD FiGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `figlobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain FiGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain FiGlobal.EmployerProfile.legacy (FiGlobal.OwnerLoans.wrapDated FiGlobal.OwnerLoans.params FiGlobal.OwnerLoans.params26 (FiGlobal.FinalInterest.dated (FiGlobal.ForeignPension.dated (FiGlobal.VatPrecision.dated (FiGlobal.LiquidationGain.dated (FiGlobal.EmployerProfile.dated (FiGlobal.IncomeCharacterConcepts.dated (FiGlobal.ExciseConcepts.dated (FiGlobal.SupplyTaxConcepts.dated (FiGlobal.ConsumptionTaxConcepts.dated 20000 true (FiGlobal.HouseholdConcepts.dated (FiGlobal.CxxConcepts.wrap (FiGlobal.CxeConcepts.wrapD (FiGlobal.CapitalLosses.dated (FiGlobal.CapitalBands.dated (FiGlobal.SecuritiesCost.dated FiGlobal.MF.dated)))))))))))))))) args
