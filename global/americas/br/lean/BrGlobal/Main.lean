import BrGlobal.SharedWiring
import BrGlobal.Model
import BrGlobal.CxxConcepts
import BrGlobal.Y2026.Model
import BrGlobal.CxeConcepts
import BrGlobal.HouseholdConcepts
import BrGlobal.MF
-- statutory corrections (cover/MF): BrGlobal.MF.dated wraps BrGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (BrGlobal.HouseholdConcepts.dated (BrGlobal.CxxConcepts.wrap (BrGlobal.CxeConcepts.wrapD BrGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BrGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (BrGlobal.SharedWiring.dated (BrGlobal.HouseholdConcepts.dated (BrGlobal.CxxConcepts.wrap (BrGlobal.CxeConcepts.wrapD BrGlobal.MF.dated)))) args
