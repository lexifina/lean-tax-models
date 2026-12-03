import DkGlobal.FamilyPay
import DkGlobal.Model
import DkGlobal.CxxConcepts
import DkGlobal.Y2026.Model
import DkGlobal.CxeConcepts
import DkGlobal.HouseholdConcepts
import DkGlobal.MF
import DkGlobal.AtpMonthly
import DkGlobal.OwnerLoans
-- statutory corrections (cover/MF): DkGlobal.MF.dated wraps DkGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (DkGlobal.HouseholdConcepts.dated (DkGlobal.CxxConcepts.wrap (DkGlobal.CxeConcepts.wrapD DkGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `dkglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain DkGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (DkGlobal.FamilyPay.dated (DkGlobal.OwnerLoans.wrapDated DkGlobal.OwnerLoans.params DkGlobal.OwnerLoans.params26 (DkGlobal.AtpMonthly.dated (DkGlobal.HouseholdConcepts.dated (DkGlobal.CxxConcepts.wrap (DkGlobal.CxeConcepts.wrapD DkGlobal.MF.dated)))))) args
