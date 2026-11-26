import SnGlobal.Model
import SnGlobal.Y2026.Model
import SnGlobal.MF
import SnGlobal.CxeConcepts
-- statutory corrections (cover/MF6): SnGlobal.MF.dated wraps SnGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SnGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (SnGlobal.CxeConcepts.wrapD SnGlobal.MF.dated) args
