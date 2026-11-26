import PwGlobal.Model
import PwGlobal.Y2026.Model

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain PwGlobal.dated args
