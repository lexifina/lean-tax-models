import KiGlobal.Model
import KiGlobal.Y2026.Model
import KiGlobal.MF
-- statutory corrections (cover/MF): KiGlobal.MF.dated wraps KiGlobal.dated; further layers build on KiGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain KiGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain KiGlobal.MF.dated args
