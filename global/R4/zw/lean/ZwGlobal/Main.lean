import ZwGlobal.Model
import ZwGlobal.Y2026.Model
import ZwGlobal.MF
import ZwGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): ZwGlobal.MF.dated wraps ZwGlobal.dated; further layers build on ZwGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain ZwGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (ZwGlobal.HouseholdConcepts.dated ZwGlobal.MF.dated) args
