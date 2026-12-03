import SiGlobal.FamilyPay
import SiGlobal.ShareAccounts
import SiGlobal.HistoricalEmployer
import SiGlobal.Model
import SiGlobal.CxxConcepts
import SiGlobal.Y2026.Model
import SiGlobal.CxeConcepts
import SiGlobal.ShareGainParticipation
import SiGlobal.HouseholdConcepts
import SiGlobal.MF
-- statutory corrections (cover/MF): SiGlobal.MF.dated wraps SiGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (SiGlobal.HouseholdConcepts.dated (SiGlobal.CxxConcepts.wrap (SiGlobal.CxeConcepts.wrapD SiGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `siglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SiGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (SiGlobal.FamilyPay.dated (SiGlobal.ShareAccounts.dated (SiGlobal.HistoricalEmployer.dated (SiGlobal.HouseholdConcepts.dated (SiGlobal.CxxConcepts.wrap (SiGlobal.ShareGainParticipation.dated SiGlobal.MF.dated)))))) args
