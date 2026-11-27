import BjGlobal.ShareIncome
import BjGlobal.Model
import BjGlobal.Y2026.Model

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BjGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (BjGlobal.ShareIncome.dated BjGlobal.dated) args
