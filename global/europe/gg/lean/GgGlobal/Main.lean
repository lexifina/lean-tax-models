import GgGlobal.Model
import GgGlobal.MF
-- statutory corrections (cover/MF6): GgGlobal.MF.dated wraps GgGlobal.dated; concept layers build on it (MF3 order)

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain GgGlobal.legacyMain GgGlobal.MF.dated args
