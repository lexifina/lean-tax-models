import ToGlobal.Model
import ToGlobal.Y2026.Model
import ToGlobal.HouseholdConcepts
import ToGlobal.MF
-- statutory corrections (cover/MF6): ToGlobal.MF.dated wraps ToGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain ToGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (ToGlobal.HouseholdConcepts.dated ToGlobal.MF.dated) args
