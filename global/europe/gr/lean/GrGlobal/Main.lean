import GrGlobal.Model
import GrGlobal.CxxConcepts
import GrGlobal.Y2026.Model
import GrGlobal.CxeConcepts
import GrGlobal.HouseholdConcepts
import GrGlobal.MF
import GrGlobal.ThresholdAssessmentConcepts
-- statutory corrections (cover/MF): GrGlobal.MF.dated wraps GrGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (GrGlobal.HouseholdConcepts.dated (GrGlobal.CxxConcepts.wrap (GrGlobal.CxeConcepts.wrapD GrGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `grglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain GrGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (GrGlobal.ThresholdAssessmentConcepts.dated (GrGlobal.HouseholdConcepts.dated (GrGlobal.CxxConcepts.wrap (GrGlobal.CxeConcepts.wrapD GrGlobal.MF.dated)))) args
