import LvGlobal.HistoricalEmployer
import LvGlobal.Model
import LvGlobal.CxxConcepts
import LvGlobal.Y2026.Model
import LvGlobal.HouseholdConcepts
import LvGlobal.MF
-- statutory corrections (cover/MF6): LvGlobal.MF.dated wraps LvGlobal.dated; concept layers build on it (MF3 order)

/-- `lvglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain LvGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (LvGlobal.HistoricalEmployer.dated (LvGlobal.HouseholdConcepts.dated (LvGlobal.CxxConcepts.wrap LvGlobal.MF.dated))) args
