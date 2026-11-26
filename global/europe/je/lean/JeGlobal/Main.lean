import JeGlobal.Model
import JeGlobal.MF
-- statutory corrections (cover/MF6): JeGlobal.MF.dated wraps JeGlobal.dated; concept layers build on it (MF3 order)

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain JeGlobal.legacyMain JeGlobal.MF.dated args
