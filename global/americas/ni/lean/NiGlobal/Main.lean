import NiGlobal.Model
import NiGlobal.Y2026.Model
import NiGlobal.MF
import NiGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): NiGlobal.MF.dated wraps NiGlobal.dated; further layers build on NiGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain NiGlobal.model args
def main (args : List String) : IO UInt32 :=
  NiGlobal.ExcisePeriod.datedMain legacyMain (NiGlobal.HouseholdConcepts.dated NiGlobal.MF.dated) args
