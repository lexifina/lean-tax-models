import MvGlobal.Model
import MvGlobal.Y2026.Model
import MvGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MvGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (MvGlobal.HouseholdConcepts.dated MvGlobal.dated) args
