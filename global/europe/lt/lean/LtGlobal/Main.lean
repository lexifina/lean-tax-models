import LtGlobal.Model
import LtGlobal.CxxConcepts
import LtGlobal.Y2026.Model
import LtGlobal.CxeConcepts
import LtGlobal.HouseholdConcepts
import LtGlobal.MF
-- statutory corrections (cover/MF): LtGlobal.MF.dated wraps LtGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (LtGlobal.HouseholdConcepts.dated (LtGlobal.CxxConcepts.wrap (LtGlobal.CxeConcepts.wrapD LtGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `ltglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain LtGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (LtGlobal.HouseholdConcepts.dated (LtGlobal.CxxConcepts.wrap (LtGlobal.CxeConcepts.wrapD LtGlobal.MF.dated))) args
