import TmGlobal.Model
import TmGlobal.Y2026.Model
import TmGlobal.MF
-- statutory corrections (cover/MF6): TmGlobal.MF.dated wraps TmGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain TmGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain TmGlobal.MF.dated args
