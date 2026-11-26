import RoGlobal.Model
import RoGlobal.CxxConcepts
import RoGlobal.Y2026.Model
import RoGlobal.CxeConcepts
import RoGlobal.HouseholdConcepts
import RoGlobal.MF
-- statutory corrections (cover/MF): RoGlobal.MF.dated wraps RoGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (RoGlobal.HouseholdConcepts.dated (RoGlobal.CxxConcepts.wrap (RoGlobal.CxeConcepts.wrapD RoGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `roglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain RoGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (RoGlobal.HouseholdConcepts.dated (RoGlobal.CxxConcepts.wrap (RoGlobal.CxeConcepts.wrapD RoGlobal.MF.dated))) args
