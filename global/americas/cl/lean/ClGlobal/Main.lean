import ClGlobal.SpousalShareIncome
import ClGlobal.SharedWiring
import ClGlobal.Model
import ClGlobal.CxxConcepts
import ClGlobal.Y2026.Model
import ClGlobal.CxeConcepts
import ClGlobal.HouseholdConcepts
import ClGlobal.MF
-- statutory corrections (cover/MF): ClGlobal.MF.dated wraps ClGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (ClGlobal.HouseholdConcepts.dated (ClGlobal.CxxConcepts.wrap (ClGlobal.CxeConcepts.wrapD ClGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `clglobal`: without `--global` exactly the 1.x `cltax`; with `--global` the kernel-2.0 output (all families). -/
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain (TaxKernel.worldMain ClTax.country) (ClGlobal.SpousalShareIncome.dated (ClGlobal.SharedWiring.dated (ClGlobal.HouseholdConcepts.dated (ClGlobal.CxxConcepts.wrap (ClGlobal.CxeConcepts.wrapD ClGlobal.MF.dated))))) args
