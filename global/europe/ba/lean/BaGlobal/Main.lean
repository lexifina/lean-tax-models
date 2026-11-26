import BaGlobal.Model
import BaGlobal.Y2026.Model
import BaGlobal.MF
-- statutory corrections (cover/MF6): BaGlobal.MF.dated wraps BaGlobal.dated; concept layers build on it (MF3 order)

/-- `baglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BaGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain BaGlobal.MF.dated args
