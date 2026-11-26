import QaGlobal.Model
import QaGlobal.Y2026.Model
import QaGlobal.CxeConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain QaGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (QaGlobal.CxeConcepts.wrapD QaGlobal.dated) args
