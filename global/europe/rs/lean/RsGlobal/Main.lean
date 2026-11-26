import RsGlobal.Model
import RsGlobal.CxxConcepts
import RsGlobal.Y2026.Model
import RsGlobal.CxeConcepts
import RsGlobal.HouseholdConcepts
import RsGlobal.MF
-- statutory corrections (cover/MF6): RsGlobal.MF.dated wraps RsGlobal.dated; concept layers build on it (MF3 order)

/-- `rsglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain RsGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (RsGlobal.HouseholdConcepts.dated (RsGlobal.CxxConcepts.wrap (RsGlobal.CxeConcepts.wrapD RsGlobal.MF.dated))) args
