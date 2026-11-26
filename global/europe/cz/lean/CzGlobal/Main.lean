import CzGlobal.Model
import CzGlobal.CxxConcepts
import CzGlobal.Y2026.Model
import CzGlobal.CxeConcepts
import CzGlobal.HouseholdConcepts
import CzGlobal.MF
import CzGlobal.ThresholdAssessmentConcepts
import CzGlobal.AssetTreatmentConcepts
import CzGlobal.EmployerMonthly
-- statutory corrections (cover/MF): CzGlobal.MF.dated wraps CzGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (CzGlobal.HouseholdConcepts.dated (CzGlobal.CxxConcepts.wrap (CzGlobal.CxeConcepts.wrapD CzGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `czglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CzGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (CzGlobal.EmployerMonthly.dated (CzGlobal.AssetTreatmentConcepts.dated (CzGlobal.ThresholdAssessmentConcepts.dated (CzGlobal.HouseholdConcepts.dated (CzGlobal.CxxConcepts.wrap (CzGlobal.CxeConcepts.wrapD CzGlobal.MF.dated)))))) args
