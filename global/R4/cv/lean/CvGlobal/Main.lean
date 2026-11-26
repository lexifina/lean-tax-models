import CvGlobal.Model
import CvGlobal.Y2026.Model
import CvGlobal.MF
-- statutory corrections (cover/MF): CvGlobal.MF.dated wraps CvGlobal.dated; further layers build on CvGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CvGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain CvGlobal.MF.dated args
