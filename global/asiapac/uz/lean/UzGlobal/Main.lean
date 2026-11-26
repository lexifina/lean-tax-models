import UzGlobal.Model
import UzGlobal.Y2026.Model
import UzGlobal.HouseholdConcepts
import UzGlobal.MF
-- statutory corrections (cover/MF6): UzGlobal.MF.dated wraps UzGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain UzGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (UzGlobal.HouseholdConcepts.dated UzGlobal.MF.dated) args
