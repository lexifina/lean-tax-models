import BbGlobal.Model
import BbGlobal.Y2026.Model
import BbGlobal.HouseholdConcepts
import BbGlobal.CxeConcepts
import BbGlobal.ServiceDisclosure

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BbGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (BbGlobal.ServiceDisclosure.dated (BbGlobal.CxeConcepts.wrapD (BbGlobal.HouseholdConcepts.dated BbGlobal.dated))) args
