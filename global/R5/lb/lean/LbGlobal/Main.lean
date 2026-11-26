import LbGlobal.Model
import LbGlobal.Y2026.Model
import LbGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain LbGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (LbGlobal.HouseholdConcepts.dated LbGlobal.dated) args
