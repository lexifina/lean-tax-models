import RwGlobal.Model
import RwGlobal.Y2026.Model
import RwGlobal.MF
import RwGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): RwGlobal.MF.dated wraps RwGlobal.dated; further layers build on RwGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain RwGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (RwGlobal.HouseholdConcepts.dated RwGlobal.MF.dated) args
