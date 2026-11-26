import BzGlobal.Model
import BzGlobal.Y2026.Model
import BzGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BzGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (BzGlobal.HouseholdConcepts.dated BzGlobal.dated) args
