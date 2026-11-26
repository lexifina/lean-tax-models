import TzGlobal.Model
import TzGlobal.Y2026.Model
import TzGlobal.MF
import TzGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): TzGlobal.MF.dated wraps TzGlobal.dated; further layers build on TzGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain TzGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (TzGlobal.HouseholdConcepts.dated TzGlobal.MF.dated) args
