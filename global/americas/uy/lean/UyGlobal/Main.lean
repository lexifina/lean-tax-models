import UyGlobal.ShareElection
import UyGlobal.Model
import UyGlobal.Y2026.Model
import UyGlobal.HouseholdConcepts
import UyGlobal.MF
import UyGlobal.CxeConcepts
-- statutory corrections (cover/MF6): UyGlobal.MF.dated wraps UyGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain UyGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (UyGlobal.ShareElection.dated (UyGlobal.CxeConcepts.wrapD (UyGlobal.HouseholdConcepts.dated UyGlobal.MF.dated))) args
