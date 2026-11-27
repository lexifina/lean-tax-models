import EtGlobal.Model
import EtGlobal.Y2026.Model
import EtGlobal.MF
import EtGlobal.Periods
import EtGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain EtGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.periodMain legacyMain (EtGlobal.HouseholdConcepts.dated EtGlobal.MF.dated) EtGlobal.periods args
