import NpGlobal.Model
import NpGlobal.CxxConcepts
import NpGlobal.Y2026.Model
import NpGlobal.Periods
import NpGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain NpGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.periodMain legacyMain (NpGlobal.HouseholdConcepts.dated (NpGlobal.CxxConcepts.wrap NpGlobal.dated)) NpGlobal.Y2026.eventPeriods26 args
