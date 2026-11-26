import GdGlobal.Model
import GdGlobal.Y2026.Model
import GdGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain GdGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (GdGlobal.HouseholdConcepts.dated GdGlobal.dated) args
