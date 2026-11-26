import XkGlobal.Model
import XkGlobal.CxxConcepts
import XkGlobal.Y2026.Model
import XkGlobal.HouseholdConcepts
import XkGlobal.MF
-- statutory corrections (cover/MF6): XkGlobal.MF.dated wraps XkGlobal.dated; concept layers build on it (MF3 order)

/-- `xkglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain XkGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (XkGlobal.HouseholdConcepts.dated (XkGlobal.CxxConcepts.wrap XkGlobal.MF.dated)) args
