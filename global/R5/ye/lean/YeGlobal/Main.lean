import YeGlobal.Model
import YeGlobal.Y2026.Model
import YeGlobal.CxeConcepts
import YeGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain YeGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (YeGlobal.HouseholdConcepts.dated (YeGlobal.CxeConcepts.wrapD YeGlobal.dated)) args
