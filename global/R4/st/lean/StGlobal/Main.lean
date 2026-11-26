import StGlobal.Model
import StGlobal.Y2026.Model

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain StGlobal.dated args
