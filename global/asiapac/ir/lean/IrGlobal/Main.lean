import IrGlobal.Model
import IrGlobal.Cover
import IrGlobal.Y2026.Model

-- optional statutory inputs: IrGlobal.Cover (keys absent by default)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain IrGlobal.dated args
