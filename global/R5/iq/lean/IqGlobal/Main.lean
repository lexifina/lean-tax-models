import IqGlobal.Model
import IqGlobal.CxxConcepts
import IqGlobal.Y2026.Model
import IqGlobal.HouseholdConcepts
import IqGlobal.CxeConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain IqGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (IqGlobal.CxeConcepts.wrapD (IqGlobal.HouseholdConcepts.dated (IqGlobal.CxxConcepts.wrap IqGlobal.dated))) args
