import MgGlobal.Model
import MgGlobal.Y2026.Model
import MgGlobal.MF
-- statutory corrections (cover/MF): MgGlobal.MF.dated wraps MgGlobal.dated; further layers build on MgGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MgGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain MgGlobal.MF.dated args
