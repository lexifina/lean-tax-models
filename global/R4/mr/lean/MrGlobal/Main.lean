import MrGlobal.Model
import MrGlobal.Y2026.Model
import MrGlobal.MF
-- statutory corrections (cover/MF): MrGlobal.MF.dated wraps MrGlobal.dated; further layers build on MrGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MrGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain MrGlobal.MF.dated args
