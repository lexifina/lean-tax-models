import PyGlobal.Model
import PyGlobal.Y2026.Model
import PyGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain PyGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (PyGlobal.HouseholdConcepts.dated PyGlobal.dated) args
