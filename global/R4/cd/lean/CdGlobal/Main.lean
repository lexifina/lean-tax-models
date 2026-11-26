import CdGlobal.Model
import CdGlobal.Y2026.Model
import CdGlobal.MF
import CdGlobal.CxeConcepts
-- statutory corrections (cover/MF): CdGlobal.MF.dated wraps CdGlobal.dated; further layers build on CdGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CdGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (CdGlobal.CxeConcepts.wrapD CdGlobal.MF.dated) args
