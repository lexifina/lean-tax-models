import MzGlobal.Model
import MzGlobal.Y2026.Model
import MzGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MzGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (MzGlobal.HouseholdConcepts.dated MzGlobal.datedMF) args
