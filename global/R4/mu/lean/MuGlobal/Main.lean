import MuGlobal.Model
import MuGlobal.Y2026.Model
import MuGlobal.Periods
import MuGlobal.Cover
import MuGlobal.MF
import MuGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): MuGlobal.MF.dated wraps MuGlobal.Cover.dated; further layers build on MuGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MuGlobal.model args
-- optional statutory inputs: MuGlobal.Cover (keys absent by default)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.headingMain legacyMain (MuGlobal.HouseholdConcepts.dated MuGlobal.MF.dated) MuGlobal.periods MuGlobal.headings args
