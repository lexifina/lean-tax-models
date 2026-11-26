import ChGlobal.Model
import ChGlobal.Y2026.Model
import ChGlobal.CxeConcepts
import ChGlobal.HouseholdConcepts
import ChGlobal.MF
-- statutory corrections (cover/MF): ChGlobal.MF.dated wraps ChGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (ChGlobal.HouseholdConcepts.dated (ChGlobal.CxeConcepts.wrapD ChGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `chglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain ChGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (ChGlobal.HouseholdConcepts.dated (ChGlobal.CxeConcepts.wrapD ChGlobal.MF.dated)) args
