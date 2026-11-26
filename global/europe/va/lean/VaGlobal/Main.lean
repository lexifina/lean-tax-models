import VaGlobal.Model
import VaGlobal.Y2026.Model

/-- `vaglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain VaGlobal.dated args
