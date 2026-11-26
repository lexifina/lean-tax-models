import HnGlobal.Model
import HnGlobal.Y2026.Model
import HnGlobal.MF
import HnGlobal.HouseholdConcepts
import HnGlobal.CxeConcepts
-- statutory corrections (cover/MF): HnGlobal.MF.dated wraps HnGlobal.dated; further layers build on HnGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain HnGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (HnGlobal.HouseholdConcepts.dated (HnGlobal.CxeConcepts.wrapD HnGlobal.MF.dated)) args
