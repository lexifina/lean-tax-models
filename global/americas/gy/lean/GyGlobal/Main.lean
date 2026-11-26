import GyGlobal.Model
import GyGlobal.Y2026.Model
import GyGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain GyGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (GyGlobal.HouseholdConcepts.dated GyGlobal.dated) args
