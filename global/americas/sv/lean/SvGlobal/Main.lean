import SvGlobal.Model
import SvGlobal.CxxConcepts
import SvGlobal.Y2026.Model
import SvGlobal.HouseholdConcepts
import SvGlobal.MF
import SvGlobal.CxeConcepts
-- statutory corrections (cover/MF): SvGlobal.MF.dated wraps SvGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (SvGlobal.HouseholdConcepts.dated (SvGlobal.CxxConcepts.wrap SvGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SvGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (SvGlobal.HouseholdConcepts.dated (SvGlobal.CxxConcepts.wrap (SvGlobal.CxeConcepts.wrapD SvGlobal.MF.dated))) args
