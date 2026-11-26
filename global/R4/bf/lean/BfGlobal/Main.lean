import BfGlobal.Model
import BfGlobal.Y2026.Model

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BfGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain BfGlobal.dated args
