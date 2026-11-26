import NgGlobal.Model
import NgGlobal.Y2026.Model
import NgGlobal.Cover
import NgGlobal.CxeConcepts
import NgGlobal.MF
import NgGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): NgGlobal.MF.dated wraps NgGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (NgGlobal.HouseholdConcepts.dated (NgGlobal.CxeConcepts.wrapD NgGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain NgGlobal.model args
-- optional statutory inputs: NgGlobal.Cover (keys absent by default)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (NgGlobal.HouseholdConcepts.dated (NgGlobal.CxeConcepts.wrapD NgGlobal.MF.dated)) args
