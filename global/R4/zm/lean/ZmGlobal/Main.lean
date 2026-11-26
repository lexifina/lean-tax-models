import ZmGlobal.Model
import ZmGlobal.Y2026.Model
import ZmGlobal.Cover
import ZmGlobal.MF
import ZmGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): ZmGlobal.MF.dated wraps ZmGlobal.Cover.dated; further layers build on ZmGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain ZmGlobal.model args
-- optional statutory inputs: ZmGlobal.Cover (keys absent by default)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (ZmGlobal.HouseholdConcepts.dated ZmGlobal.MF.dated) args
