import GeGlobal.Model
import GeGlobal.Y2026.Model
import GeGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain GeGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (GeGlobal.HouseholdConcepts.dated GeGlobal.dated) args
