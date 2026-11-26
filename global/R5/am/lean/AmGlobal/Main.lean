import AmGlobal.Model
import AmGlobal.CxxConcepts
import AmGlobal.Y2026.Model
import AmGlobal.HouseholdConcepts
import AmGlobal.CxeConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain AmGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (AmGlobal.CxeConcepts.wrapD (AmGlobal.HouseholdConcepts.dated (AmGlobal.CxxConcepts.wrap AmGlobal.dated))) args
