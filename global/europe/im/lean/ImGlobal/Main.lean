import ImGlobal.Model
import ImGlobal.MF
-- statutory corrections (cover/MF6): ImGlobal.MF.dated wraps ImGlobal.dated; concept layers build on it (MF3 order)

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain ImGlobal.legacyMain ImGlobal.MF.dated args
