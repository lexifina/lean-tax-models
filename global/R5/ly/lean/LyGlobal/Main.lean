import LyGlobal.Model
import LyGlobal.Y2026.Model
import LyGlobal.MF
-- statutory corrections (cover/MF6): LyGlobal.MF.dated wraps LyGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain LyGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain LyGlobal.MF.dated args
