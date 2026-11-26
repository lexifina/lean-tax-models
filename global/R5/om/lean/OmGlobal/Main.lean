import OmGlobal.Model
import OmGlobal.Y2026.Model
import OmGlobal.CxeConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain OmGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (OmGlobal.CxeConcepts.wrapD OmGlobal.dated) args
