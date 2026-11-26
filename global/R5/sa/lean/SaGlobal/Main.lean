import SaGlobal.Model
import SaGlobal.Y2026.Model
import SaGlobal.CxeConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SaGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (SaGlobal.CxeConcepts.wrapD SaGlobal.dated) args
