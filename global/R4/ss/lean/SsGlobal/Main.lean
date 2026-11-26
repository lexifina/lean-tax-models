import SsGlobal.Model
import SsGlobal.Y2026.Model

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain SsGlobal.dated args
