import KzGlobal.Model
import KzGlobal.Y2026.Model
import KzGlobal.HouseholdConcepts
import KzGlobal.MF
import KzGlobal.CxeConcepts
-- statutory corrections (cover/MF6): KzGlobal.MF.dated wraps KzGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain KzGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (KzGlobal.CxeConcepts.wrapD (KzGlobal.HouseholdConcepts.dated KzGlobal.MF.dated)) args
