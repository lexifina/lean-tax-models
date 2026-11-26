import MhGlobal.Model
import MhGlobal.Y2026.Model
import MhGlobal.ExciseConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MhGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (MhGlobal.ExciseConcepts.dated MhGlobal.dated) args
