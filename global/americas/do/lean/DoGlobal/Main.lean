import DoGlobal.Model
import DoGlobal.Y2026.Model
import DoGlobal.MF
import DoGlobal.HouseholdConcepts
import DoGlobal.CxeConcepts
-- statutory corrections (cover/MF): DoGlobal.MF.dated wraps DoGlobal.dated; further layers build on DoGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain DoGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (DoGlobal.CxeConcepts.wrapD (DoGlobal.HouseholdConcepts.dated DoGlobal.MF.dated)) args
