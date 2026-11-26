import MeGlobal.Model
import MeGlobal.Y2026.Model
import MeGlobal.HouseholdConcepts
import MeGlobal.MF
-- statutory corrections (cover/MF6): MeGlobal.MF.dated wraps MeGlobal.dated; concept layers build on it (MF3 order)

/-- `meglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MeGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (MeGlobal.HouseholdConcepts.dated MeGlobal.MF.dated) args
