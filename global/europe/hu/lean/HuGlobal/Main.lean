import HuGlobal.HistoricalEmployer
import HuGlobal.Model
import HuGlobal.CxxConcepts
import HuGlobal.Y2026.Model
import HuGlobal.HouseholdConcepts
import HuGlobal.MF
import HuGlobal.CxeConcepts
import HuGlobal.TaxAllocationConcepts
-- statutory corrections (cover/MF): HuGlobal.MF.dated wraps HuGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (HuGlobal.TaxAllocationConcepts.dated (HuGlobal.HouseholdConcepts.dated (HuGlobal.CxxConcepts.wrap (HuGlobal.CxeConcepts.wrapD HuGlobal.MF.dated)))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `huglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain HuGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (HuGlobal.HistoricalEmployer.dated (HuGlobal.TaxAllocationConcepts.dated (HuGlobal.HouseholdConcepts.dated (HuGlobal.CxxConcepts.wrap (HuGlobal.CxeConcepts.wrapD HuGlobal.MF.dated))))) args
