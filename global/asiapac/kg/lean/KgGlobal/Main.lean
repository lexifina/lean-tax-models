import KgGlobal.Model
import KgGlobal.Y2026.Model
import KgGlobal.HouseholdConcepts
import KgGlobal.MF
-- statutory corrections (cover/MF6): KgGlobal.MF.dated wraps KgGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain KgGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (KgGlobal.HouseholdConcepts.dated KgGlobal.MF.dated) args
