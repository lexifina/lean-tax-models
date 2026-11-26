import TtGlobal.Model
import TtGlobal.Y2026.Model
import TtGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain TtGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (TtGlobal.HouseholdConcepts.dated TtGlobal.dated) args
