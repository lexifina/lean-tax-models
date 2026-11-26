import SmGlobal.Model
import SmGlobal.CxxConcepts
import SmGlobal.Y2026.Model
import SmGlobal.HouseholdConcepts

/-- `smglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SmGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (SmGlobal.HouseholdConcepts.dated (SmGlobal.CxxConcepts.wrap SmGlobal.dated)) args
