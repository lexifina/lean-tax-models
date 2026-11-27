import SeGlobal.Model
import SeGlobal.CxxConcepts
import SeGlobal.Y2026.Model
import SeGlobal.CxeConcepts
import SeGlobal.ShareLoss
import SeGlobal.HouseholdConcepts
import SeGlobal.MF
import SeGlobal.HistoricalEmployer
-- statutory corrections (cover/MF): SeGlobal.MF.dated wraps SeGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (SeGlobal.HouseholdConcepts.dated (SeGlobal.CxxConcepts.wrap (SeGlobal.CxeConcepts.wrapD SeGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `seglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SeGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (SeGlobal.HistoricalEmployer.dated (SeGlobal.Y2026.Property.datedPropertyNotes (SeGlobal.Other.datedVehicleStatus (SeGlobal.HouseholdConcepts.dated (SeGlobal.CxxConcepts.wrap (SeGlobal.ShareLoss.dated (SeGlobal.CxeConcepts.wrapD SeGlobal.MF.dated))))))) args
