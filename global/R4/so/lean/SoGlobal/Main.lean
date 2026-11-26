import SoGlobal.Model
import SoGlobal.Y2026.Model

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain SoGlobal.dated args
