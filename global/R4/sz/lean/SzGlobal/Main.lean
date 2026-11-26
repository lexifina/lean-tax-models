import SzGlobal.Model
import SzGlobal.Y2026.Model
import SzGlobal.HouseholdConcepts
import SzGlobal.MF
-- statutory corrections (cover/MF6): SzGlobal.MF.dated wraps SzGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SzGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (SzGlobal.HouseholdConcepts.dated SzGlobal.MF.dated) args
