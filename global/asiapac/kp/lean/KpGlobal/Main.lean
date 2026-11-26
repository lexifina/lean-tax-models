import KpGlobal.Model
import KpGlobal.Y2026.Model

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain KpGlobal.dated args
