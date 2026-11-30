import IlGlobal.Model
import IlGlobal.CxxConcepts
import IlGlobal.Y2026.Model
import IlGlobal.Cover
import IlGlobal.CxeConcepts
import IlGlobal.MF
import IlGlobal.HouseholdConcepts
import IlGlobal.OwnerLoans
-- statutory corrections (cover/MF): IlGlobal.MF.dated wraps IlGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (IlGlobal.HouseholdConcepts.dated (IlGlobal.CxxConcepts.wrap (IlGlobal.CxeConcepts.wrapD IlGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain IlGlobal.model args
-- optional statutory inputs: IlGlobal.Cover (keys absent by default)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (IlGlobal.OwnerLoans.wrapDated IlGlobal.OwnerLoans.params IlGlobal.OwnerLoans.params26 (IlGlobal.HouseholdConcepts.dated (IlGlobal.CxxConcepts.wrap (IlGlobal.CxeConcepts.wrapD IlGlobal.MF.dated)))) args
