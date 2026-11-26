import LsGlobal.Model
import LsGlobal.Y2026.Model
import LsGlobal.HouseholdConcepts
import LsGlobal.MF
-- statutory corrections (cover/MF6): LsGlobal.MF.dated wraps LsGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain LsGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (LsGlobal.HouseholdConcepts.dated LsGlobal.MF.dated) args
