import BtGlobal.Model
import BtGlobal.Y2026.Model
import BtGlobal.MF
-- statutory corrections (cover/MF6): BtGlobal.MF.dated wraps BtGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BtGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain BtGlobal.MF.dated args
