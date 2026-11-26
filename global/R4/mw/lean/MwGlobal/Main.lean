import MwGlobal.Model
import MwGlobal.Y2026.Model
import MwGlobal.HouseholdConcepts
import MwGlobal.MF
-- statutory corrections (cover/MF6): MwGlobal.MF.dated wraps MwGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MwGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (MwGlobal.HouseholdConcepts.dated MwGlobal.MF.dated) args
