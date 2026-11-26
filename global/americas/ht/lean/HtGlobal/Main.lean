import HtGlobal.Model
import HtGlobal.Y2026.Model
import HtGlobal.Periods
import HtGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain HtGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.periodMain legacyMain (HtGlobal.HouseholdConcepts.dated HtGlobal.dated) HtGlobal.periods args
