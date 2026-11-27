import IdGlobal.ExchangeShareIncome
import IdGlobal.FoodLandRun
import IdGlobal.Model
import IdGlobal.CxxConcepts
import IdGlobal.Y2026.Model
import IdGlobal.Cover
import IdGlobal.CxeConcepts
import IdGlobal.MF
import IdGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): IdGlobal.MF.dated wraps IdGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (IdGlobal.HouseholdConcepts.dated (IdGlobal.CxxConcepts.wrap (IdGlobal.CxeConcepts.wrapD IdGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain IdGlobal.model args
-- optional statutory inputs: IdGlobal.Cover (keys absent by default)
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 incomplete: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

def main (args : List String) : IO UInt32 :=
  IdGlobal.FoodLandRun.main legacyMain (IdGlobal.ExchangeShareIncome.dated (datedBusinessDisposalCoverage (IdGlobal.HouseholdConcepts.dated (IdGlobal.CxxConcepts.wrap (IdGlobal.CxeConcepts.wrapD IdGlobal.MF.dated))))) args
