import PsGlobal.Model
import PsGlobal.CxxConcepts
import PsGlobal.Y2026.Model
import PsGlobal.HouseholdConcepts
import PsGlobal.CxeConcepts
import PsGlobal.MF
-- statutory corrections (cover/MF6): PsGlobal.MF.dated wraps PsGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain PsGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (PsGlobal.HouseholdConcepts.dated (PsGlobal.CxxConcepts.wrap (PsGlobal.CxeConcepts.wrapD PsGlobal.MF.dated))) args
