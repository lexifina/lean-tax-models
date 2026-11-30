import UsGlobal.Residence
import UsGlobal.SharedWiring
import UsGlobal.IncomeComponents
import UsGlobal.Model
import UsGlobal.CxxConcepts
import UsGlobal.Y2026.Model
import UsGlobal.HouseholdConcepts
import UsGlobal.CxeConcepts
import UsGlobal.MF
import UsGlobal.ExciseConcepts
import UsGlobal.AssetTreatmentConcepts
import UsGlobal.OwnerLoans
-- statutory corrections (cover/MF): UsGlobal.MF.dated wraps UsGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (UsGlobal.HouseholdConcepts.dated (UsGlobal.CxxConcepts.wrap (UsGlobal.CxeConcepts.wrapD UsGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- residence (G-gfr2-US, 2026-11-30): UsGlobal.Residence.dated is the outermost layer (nonresident alien, 26 U.S.C. 871)
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain UsGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (UsGlobal.OwnerLoans.wrapDated UsGlobal.OwnerLoans.params UsGlobal.OwnerLoans.params26 (UsGlobal.Residence.dated (UsGlobal.AssetTreatmentConcepts.dated (UsGlobal.ExciseConcepts.dated (UsGlobal.SharedWiring.dated (UsGlobal.IncomeComponents.dated (UsGlobal.HouseholdConcepts.dated (UsGlobal.CxxConcepts.wrap (UsGlobal.CxeConcepts.wrapD UsGlobal.MF.dated))))))))) args
