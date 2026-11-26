import SlGlobal.Model
import SlGlobal.Y2026.Model
import SlGlobal.MF
import SlGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): SlGlobal.MF.dated wraps SlGlobal.dated; further layers build on SlGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SlGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (SlGlobal.HouseholdConcepts.dated SlGlobal.MF.dated) args
