import CrGlobal.RetainedShareIncome
import CrGlobal.ShareElection
import CrGlobal.Model
import CrGlobal.Y2026.Model
import CrGlobal.HouseholdConcepts
import CrGlobal.CxeConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CrGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (CrGlobal.RetainedShareIncome.dated (CrGlobal.ShareElection.dated (CrGlobal.CxeConcepts.wrapD (CrGlobal.HouseholdConcepts.dated CrGlobal.dated)))) args
