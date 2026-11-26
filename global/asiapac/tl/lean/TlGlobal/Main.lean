import TlGlobal.Model
import TlGlobal.Y2026.Model

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain TlGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain TlGlobal.dated args
