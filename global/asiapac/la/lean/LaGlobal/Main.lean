import LaGlobal.Model
import LaGlobal.Y2026.Model
import LaGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain LaGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (LaGlobal.HouseholdConcepts.dated LaGlobal.dated) args
