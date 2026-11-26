import TrGlobal.Model
import TrGlobal.Y2026.Model
import TrGlobal.Cover
import TrGlobal.CxeConcepts
import TrGlobal.HouseholdConcepts
import TrGlobal.MF
import TrGlobal.Property2025Run
-- statutory corrections (cover/MF): TrGlobal.MF.dated wraps TrGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (TrGlobal.HouseholdConcepts.dated (TrGlobal.CxeConcepts.wrapD TrGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain TrGlobal.model args
-- optional statutory inputs: TrGlobal.Cover (keys absent by default)
def main (args : List String) : IO UInt32 :=
  TrGlobal.Property2025Run.main legacyMain (TrGlobal.HouseholdConcepts.dated (TrGlobal.CxeConcepts.wrapD TrGlobal.MF.dated)) args
