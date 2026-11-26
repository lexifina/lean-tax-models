import BeGlobal.Model
import BeGlobal.Y2026.Model
import BeGlobal.Cover
import BeGlobal.CxeConcepts
import BeGlobal.HouseholdConcepts
import BeGlobal.MF
import BeGlobal.OtherTaxes2025Run
-- statutory corrections (cover/MF): BeGlobal.MF.dated wraps BeGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (BeGlobal.HouseholdConcepts.dated (BeGlobal.CxeConcepts.wrapD BeGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `beglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BeGlobal.model args
def main (args : List String) : IO UInt32 :=
  BeGlobal.OtherTaxes2025Run.main legacyMain (BeGlobal.HouseholdConcepts.dated (BeGlobal.CxeConcepts.wrapD BeGlobal.MF.dated)) args
