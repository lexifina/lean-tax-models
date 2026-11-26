import VeGlobal.Model
import VeGlobal.Y2026.Model
import VeGlobal.HouseholdConcepts
import VeGlobal.MF
-- statutory corrections (cover/MF): VeGlobal.MF.dated wraps VeGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (VeGlobal.HouseholdConcepts.dated VeGlobal.MF.dated); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain VeGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (VeGlobal.HouseholdConcepts.dated VeGlobal.MF.dated) args
