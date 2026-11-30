import NlGlobal.Model
import NlGlobal.CxxConcepts
import NlGlobal.Y2026.Model
import NlGlobal.Cover
import NlGlobal.CxeConcepts
import NlGlobal.HouseholdConcepts
import NlGlobal.MF
import NlGlobal.IncomeCharacterConcepts
import NlGlobal.AssetTreatmentConcepts
import NlGlobal.CashReliefsRun
import NlGlobal.DividendTreatment
import NlGlobal.DividendAccounting
import NlGlobal.PurchaseValue
import NlGlobal.OwnerLoans
-- statutory corrections (cover/MF): NlGlobal.MF.dated wraps NlGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (NlGlobal.HouseholdConcepts.dated (NlGlobal.CxxConcepts.wrap (NlGlobal.CxeConcepts.wrapD NlGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `nlglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain NlGlobal.model args
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 incomplete: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

def main (args : List String) : IO UInt32 :=
  NlGlobal.CashReliefsRun.main legacyMain (NlGlobal.F2Gains0.annualDated <| NlGlobal.OwnerLoans.wrapDated NlGlobal.OwnerLoans.params NlGlobal.OwnerLoans.params26 (NlGlobal.AssetTreatmentConcepts.dated (NlGlobal.IncomeCharacterConcepts.dated (datedBusinessDisposalCoverage (NlGlobal.HouseholdConcepts.dated (NlGlobal.PurchaseValue.dated (NlGlobal.DividendTreatment.dated (NlGlobal.CxxConcepts.wrap (NlGlobal.CxeConcepts.wrapD NlGlobal.MF.dated))))))))) args
