import SyGlobal.Model
import SyGlobal.Y2026.Model

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain SyGlobal.dated args
