import GaGlobal.Model
import GaGlobal.Y2026.Model
import GaGlobal.MF
-- statutory corrections (cover/MF): GaGlobal.MF.dated wraps GaGlobal.dated; further layers build on GaGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain GaGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain GaGlobal.MF.dated args
