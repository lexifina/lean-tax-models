import EeGlobal.Model
import EeGlobal.CxxConcepts
import EeGlobal.Y2026.Model
import EeGlobal.HouseholdConcepts
import EeGlobal.MF
-- statutory corrections (cover/MF6): EeGlobal.MF.dated wraps EeGlobal.dated; concept layers build on it (MF3 order)

/-- `eeglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain EeGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (EeGlobal.HouseholdConcepts.dated (EeGlobal.CxxConcepts.wrap EeGlobal.MF.dated)) args
