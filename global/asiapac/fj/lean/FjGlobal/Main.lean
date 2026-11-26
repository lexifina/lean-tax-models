import FjGlobal.Model
import FjGlobal.Y2026.Model
import FjGlobal.MF
import FjGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): FjGlobal.MF.dated wraps FjGlobal.dated; further layers build on FjGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain FjGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (FjGlobal.HouseholdConcepts.dated FjGlobal.MF.dated) args
