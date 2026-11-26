import ErGlobal.Model
import ErGlobal.Y2026.Model

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain ErGlobal.dated args
