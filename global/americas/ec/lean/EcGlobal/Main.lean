import EcGlobal.ShareIncome
import EcGlobal.Model
import EcGlobal.Y2026.Model
import EcGlobal.HouseholdConcepts
import EcGlobal.CxeConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain EcGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (EcGlobal.ShareIncome.dated (EcGlobal.CxeConcepts.wrapD (EcGlobal.HouseholdConcepts.dated EcGlobal.dated))) args
