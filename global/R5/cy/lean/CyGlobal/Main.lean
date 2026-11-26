import CyGlobal.Model
import CyGlobal.CxxConcepts
import CyGlobal.Y2026.Model
import CyGlobal.CxeConcepts
import CyGlobal.HouseholdConcepts
import CyGlobal.ThresholdAssessmentConcepts

/-- `cyglobal`: without `--global` exactly the 1.x `cytax` (its `main`, renamed); with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CyGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (CyGlobal.ThresholdAssessmentConcepts.dated (CyGlobal.HouseholdConcepts.dated (CyGlobal.CxxConcepts.wrap (CyGlobal.CxeConcepts.wrapD CyGlobal.dated)))) args
