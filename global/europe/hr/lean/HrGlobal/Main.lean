import HrGlobal.Model
import HrGlobal.CxxConcepts
import HrGlobal.Y2026.Model
import HrGlobal.CxeConcepts
import HrGlobal.HouseholdConcepts
import HrGlobal.MF
import HrGlobal.ThresholdAssessmentConcepts
-- statutory corrections (cover/MF): HrGlobal.MF.dated wraps HrGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (HrGlobal.HouseholdConcepts.dated (HrGlobal.CxxConcepts.wrap (HrGlobal.CxeConcepts.wrapD HrGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `hrglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain HrGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (HrGlobal.ThresholdAssessmentConcepts.dated (HrGlobal.HouseholdConcepts.dated (HrGlobal.CxxConcepts.wrap (HrGlobal.CxeConcepts.wrapD HrGlobal.MF.dated)))) args
