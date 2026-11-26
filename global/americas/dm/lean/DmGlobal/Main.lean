import DmGlobal.Model
import DmGlobal.Y2026.Model
import DmGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain DmGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (DmGlobal.HouseholdConcepts.dated DmGlobal.dated) args
