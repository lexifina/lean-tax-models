import AlGlobal.Liquidation
import AlGlobal.Model
import AlGlobal.Y2026.Model
import AlGlobal.HouseholdConcepts
import AlGlobal.MF
import AlGlobal.CxeConcepts
-- statutory corrections (cover/MF6): AlGlobal.MF.dated wraps AlGlobal.dated; concept layers build on it (MF3 order)

/-- `alglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain AlGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (AlGlobal.Liquidation.dated (AlGlobal.CxeConcepts.wrapD (AlGlobal.HouseholdConcepts.dated AlGlobal.MF.dated))) args
