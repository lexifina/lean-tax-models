import GtGlobal.Model
import GtGlobal.Y2026.Model
import GtGlobal.HouseholdConcepts
import GtGlobal.CxeConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain GtGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (GtGlobal.HouseholdConcepts.dated (GtGlobal.CxeConcepts.wrapD GtGlobal.dated)) args
