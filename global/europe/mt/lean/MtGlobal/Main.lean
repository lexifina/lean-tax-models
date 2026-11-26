import MtGlobal.Model
import MtGlobal.CxxConcepts
import MtGlobal.Y2026.Model
import MtGlobal.CxeConcepts
import MtGlobal.HouseholdConcepts
import MtGlobal.MF
-- statutory corrections (cover/MF6): MtGlobal.MF.dated wraps MtGlobal.dated; concept layers build on it (MF3 order)

/-- `mtglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MtGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (MtGlobal.HouseholdConcepts.dated (MtGlobal.CxxConcepts.wrap (MtGlobal.CxeConcepts.wrapD MtGlobal.MF.dated))) args
