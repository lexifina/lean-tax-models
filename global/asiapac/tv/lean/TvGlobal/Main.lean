import TvGlobal.Model
import TvGlobal.Y2026.Model
import TvGlobal.MF
-- statutory corrections (cover/MF6): TvGlobal.MF.dated wraps TvGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain TvGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain TvGlobal.MF.dated args
