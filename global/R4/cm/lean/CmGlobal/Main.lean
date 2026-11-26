import CmGlobal.Model
import CmGlobal.Y2026.Model
import CmGlobal.MF
import CmGlobal.CxeConcepts
-- statutory corrections (cover/MF): CmGlobal.MF.dated wraps CmGlobal.dated; further layers build on CmGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CmGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (CmGlobal.CxeConcepts.wrapD CmGlobal.MF.dated) args
