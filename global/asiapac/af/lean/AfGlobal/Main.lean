import AfGlobal.Model
import AfGlobal.Y2026.Model

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain AfGlobal.dated args
