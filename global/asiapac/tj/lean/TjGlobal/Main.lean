import TjGlobal.Model
import TjGlobal.Y2026.Model
import TjGlobal.HouseholdConcepts
import TjGlobal.MF
-- statutory corrections (cover/MF6): TjGlobal.MF.dated wraps TjGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain TjGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (TjGlobal.HouseholdConcepts.dated TjGlobal.MF.dated) args
