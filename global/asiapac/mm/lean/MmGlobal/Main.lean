import MmGlobal.Model
import MmGlobal.Y2026.Model
import MmGlobal.CxeConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MmGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (MmGlobal.CxeConcepts.wrapD MmGlobal.dated) args
