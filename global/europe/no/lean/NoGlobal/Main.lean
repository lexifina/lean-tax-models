import NoGlobal.FamilyPay
import NoGlobal.Model
import NoGlobal.CxxConcepts
import NoGlobal.Y2026.Model
import NoGlobal.CxeConcepts
import NoGlobal.HouseholdConcepts
import NoGlobal.MF
import NoGlobal.OwnerLoans
-- statutory corrections (cover/MF): NoGlobal.MF.dated wraps NoGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (NoGlobal.HouseholdConcepts.dated (NoGlobal.CxxConcepts.wrap (NoGlobal.CxeConcepts.wrapD NoGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `noglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain NoGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (NoGlobal.FamilyPay.dated (NoGlobal.OwnerLoans.wrapDated NoGlobal.OwnerLoans.params NoGlobal.OwnerLoans.params26 (NoGlobal.HouseholdConcepts.dated (NoGlobal.CxxConcepts.wrap (NoGlobal.CxeConcepts.wrapD NoGlobal.MF.dated))))) args
