import UaGlobal.Model
import UaGlobal.CxxConcepts
import UaGlobal.Y2026.Model
import UaGlobal.CxeConcepts
import UaGlobal.HouseholdConcepts
import UaGlobal.MF
-- statutory corrections (cover/MF): UaGlobal.MF.dated wraps UaGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (UaGlobal.HouseholdConcepts.dated (UaGlobal.CxxConcepts.wrap (UaGlobal.CxeConcepts.wrapD UaGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `uaglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain UaGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (UaGlobal.HouseholdConcepts.dated (UaGlobal.CxxConcepts.wrap (UaGlobal.CxeConcepts.wrapD UaGlobal.MF.dated))) args
