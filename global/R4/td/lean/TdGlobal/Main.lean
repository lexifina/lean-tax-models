import TdGlobal.Model
import TdGlobal.Y2026.Model

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain TdGlobal.dated args
