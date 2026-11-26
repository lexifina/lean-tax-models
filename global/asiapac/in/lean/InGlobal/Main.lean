import InGlobal.Model
import InGlobal.CxxConcepts
import InGlobal.Y2026.Model
import InGlobal.Periods
import InGlobal.Cover
import InGlobal.HouseholdConcepts
import InGlobal.CxeConcepts
import InGlobal.MF
import InGlobal.PropertyRun
-- statutory corrections (cover/MF): InGlobal.MF.dated wraps InGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (InGlobal.HouseholdConcepts.dated (InGlobal.CxxConcepts.wrap (InGlobal.CxeConcepts.wrapD InGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain InGlobal.model args
-- optional statutory inputs: InGlobal.Cover (keys absent by default)
def main (args : List String) : IO UInt32 :=
  InGlobal.PropertyRun.main legacyMain (InGlobal.HouseholdConcepts.dated (InGlobal.CxxConcepts.wrap (InGlobal.CxeConcepts.wrapD InGlobal.MF.dated))) InGlobal.periods args
