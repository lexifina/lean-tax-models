import LrGlobal.Model
import LrGlobal.Y2026.Model
import LrGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain LrGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (LrGlobal.HouseholdConcepts.dated LrGlobal.dated) args
