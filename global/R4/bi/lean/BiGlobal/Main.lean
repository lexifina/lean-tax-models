import BiGlobal.Model
import BiGlobal.Accommodation

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BiGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain BiGlobal.Accommodation.dated args
