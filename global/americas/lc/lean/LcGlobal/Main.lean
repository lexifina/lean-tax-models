import LcGlobal.Model
import LcGlobal.Y2026.Model
import LcGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain LcGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (LcGlobal.HouseholdConcepts.dated LcGlobal.dated) args
