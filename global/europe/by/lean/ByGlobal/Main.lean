import ByGlobal.Model
import ByGlobal.CxxConcepts
import ByGlobal.Y2026.Model
import ByGlobal.HouseholdConcepts
import ByGlobal.CxeConcepts
import ByGlobal.MF
-- statutory corrections (cover/MF6): ByGlobal.MF.dated wraps ByGlobal.dated; concept layers build on it (MF3 order)

/-- `byglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain ByGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (ByGlobal.HouseholdConcepts.dated (ByGlobal.CxxConcepts.wrap (ByGlobal.CxeConcepts.wrapD ByGlobal.MF.dated))) args
