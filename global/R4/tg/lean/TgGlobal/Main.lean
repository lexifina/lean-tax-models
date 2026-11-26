import TgGlobal.Model
import TgGlobal.CxxConcepts
import TgGlobal.Y2026.Model

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain TgGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (TgGlobal.CxxConcepts.wrap TgGlobal.dated) args
