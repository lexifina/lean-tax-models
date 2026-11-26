import MdGlobal.Model
import MdGlobal.Y2026.Model
import MdGlobal.HouseholdConcepts
import MdGlobal.MF
-- statutory corrections (cover/MF6): MdGlobal.MF.dated wraps MdGlobal.dated; concept layers build on it (MF3 order)

/-- `mdglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MdGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (MdGlobal.HouseholdConcepts.dated MdGlobal.MF.dated) args
