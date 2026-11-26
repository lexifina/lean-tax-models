import BwGlobal.Model
import BwGlobal.Y2026.Model
import BwGlobal.HouseholdConcepts
import BwGlobal.MF
-- statutory corrections (cover/MF6): BwGlobal.MF.dated wraps BwGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BwGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (BwGlobal.HouseholdConcepts.dated BwGlobal.MF.dated) args
