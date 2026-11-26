import JmGlobal.Model
import JmGlobal.Y2026.Model
import JmGlobal.MF
import JmGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): JmGlobal.MF.dated wraps JmGlobal.dated; further layers build on JmGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain JmGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (JmGlobal.HouseholdConcepts.dated JmGlobal.MF.dated) args
