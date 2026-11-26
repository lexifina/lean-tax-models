import ScGlobal.Model
import ScGlobal.Y2026.Model
import ScGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain ScGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (ScGlobal.HouseholdConcepts.dated ScGlobal.dated) args
