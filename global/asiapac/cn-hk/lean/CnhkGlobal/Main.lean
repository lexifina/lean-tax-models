import CnhkGlobal.SharedWiring
import CnhkGlobal.Model
import CnhkGlobal.Y2026.Model
import CnhkGlobal.Periods
import CnhkGlobal.Cover
import CnhkGlobal.CxeConcepts
import CnhkGlobal.MF
import CnhkGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): CnhkGlobal.MF.dated wraps CnhkGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (CnhkGlobal.HouseholdConcepts.dated (CnhkGlobal.CxeConcepts.wrapD CnhkGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- No 1.x exe exists for CN-HK: legacy mode runs the global model too (each line read as `ofCanon`). -/
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.periodMain (fun a => TaxKernel.Global.globalRun CnhkGlobal.model ("--global" :: a)) (CnhkGlobal.HouseholdConcepts.dated (CnhkGlobal.CxeConcepts.wrapD (CnhkGlobal.SharedWiring.dated CnhkGlobal.MF.dated))) CnhkGlobal.periods args
