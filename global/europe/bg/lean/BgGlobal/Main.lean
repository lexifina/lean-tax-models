import BgGlobal.Model
import BgGlobal.CxxConcepts
import BgGlobal.Y2026.Model
import BgGlobal.CxeConcepts
import BgGlobal.HouseholdConcepts
import BgGlobal.MF
-- statutory corrections (cover/MF): BgGlobal.MF.dated wraps BgGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (BgGlobal.HouseholdConcepts.dated (BgGlobal.CxxConcepts.wrap (BgGlobal.CxeConcepts.wrapD BgGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `bgglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BgGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (BgGlobal.HouseholdConcepts.dated (BgGlobal.CxxConcepts.wrap (BgGlobal.CxeConcepts.wrapD BgGlobal.MF.dated))) args
