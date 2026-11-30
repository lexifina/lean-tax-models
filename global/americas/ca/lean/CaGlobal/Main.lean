import CaGlobal.HistoricalEmployer
import CaGlobal.SharedWiring
import CaGlobal.BcTransferRun
import CaGlobal.EmploymentBenefits
import CaGlobal.Model
import CaGlobal.CxxConcepts
import CaGlobal.Y2026.Model
import CaGlobal.HouseholdConcepts
import CaGlobal.CxeConcepts
import CaGlobal.MF
import CaGlobal.BenefitConditions
import CaGlobal.OwnerLoans
import CaGlobal.Residence
-- statutory corrections (cover/MF): CaGlobal.MF.dated wraps CaGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (CaGlobal.HouseholdConcepts.dated (CaGlobal.CxxConcepts.wrap (CaGlobal.CxeConcepts.wrapD CaGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- residence (G-gfr2b-CA, 2026-11-30): CaGlobal.Residence.dated is the outermost layer (non-resident: ITA ss. 115, 118.94, 212; Taxation Act, 2007 ss. 4, 10.1, 20 (9), 21.1, 24)
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CaGlobal.model args
def main (args : List String) : IO UInt32 :=
  CaGlobal.BcTransferRun.main legacyMain (CaGlobal.Residence.dated (CaGlobal.OwnerLoans.wrapDated CaGlobal.OwnerLoans.params CaGlobal.OwnerLoans.params26 (CaGlobal.HistoricalEmployer.dated (CaGlobal.BenefitConditions.dated (CaGlobal.SharedWiring.dated (CaGlobal.EmploymentBenefits.dated (CaGlobal.HouseholdConcepts.dated (CaGlobal.CxxConcepts.wrap (CaGlobal.CxeConcepts.wrapD CaGlobal.MF.dated))))))))) args
