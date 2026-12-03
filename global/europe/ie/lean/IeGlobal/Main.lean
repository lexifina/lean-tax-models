import IeGlobal.Reacquired
import IeGlobal.BondDiscount
import IeGlobal.FamilyPay
import IeGlobal.Model
import IeGlobal.CxxConcepts
import IeGlobal.Y2026.Model
import IeGlobal.Cover
import IeGlobal.CxeConcepts
import IeGlobal.HouseholdConcepts
import IeGlobal.MF
import IeGlobal.IncomeCharacterConcepts
import IeGlobal.AssetTreatmentConcepts
import IeGlobal.ShareLoss
import IeGlobal.EmployerRetirement
import IeGlobal.OwnerLoans
-- statutory corrections (cover/MF): IeGlobal.MF.dated wraps IeGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (IeGlobal.HouseholdConcepts.dated (IeGlobal.CxxConcepts.wrap (IeGlobal.CxeConcepts.wrapD IeGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `ieglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain IeGlobal.model args
def main (args : List String) : IO UInt32 :=
  -- Act20/2024 ss.58-59,61: separately report actual notified employer contributions.
  TaxKernel.Global.datedMain legacyMain (IeGlobal.Reacquired.dated (IeGlobal.BondDiscount.dated (IeGlobal.FamilyPay.dated (IeGlobal.OwnerLoans.wrapDated IeGlobal.OwnerLoans.params IeGlobal.OwnerLoans.params26 (IeGlobal.EmployerRetirement.dated (IeGlobal.ShareLoss.dated (IeGlobal.AssetTreatmentConcepts.dated (IeGlobal.IncomeCharacterConcepts.dated (IeGlobal.HouseholdConcepts.dated (IeGlobal.CxxConcepts.wrap (IeGlobal.CxeConcepts.wrapD IeGlobal.MF.dated))))))))))) args
