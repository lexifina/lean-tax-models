import BnGlobal.Model
import BnGlobal.Y2026.Model

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BnGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain BnGlobal.dated args
