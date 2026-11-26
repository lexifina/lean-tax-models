import ArGlobal.Model
import ArGlobal.CxxConcepts
import ArGlobal.Y2026.Model
import ArGlobal.CxeConcepts
import ArGlobal.MF
import ArGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): ArGlobal.MF.dated wraps ArGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (ArGlobal.HouseholdConcepts.dated (ArGlobal.CxxConcepts.wrap (ArGlobal.CxeConcepts.wrapD ArGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain ArGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (ArGlobal.HouseholdConcepts.dated (ArGlobal.CxxConcepts.wrap (ArGlobal.CxeConcepts.wrapD ArGlobal.MF.dated))) args
