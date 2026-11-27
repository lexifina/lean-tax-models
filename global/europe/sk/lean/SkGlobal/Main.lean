import SkGlobal.Model
import SkGlobal.Y2026.Model
import SkGlobal.CxeConcepts
import SkGlobal.HouseholdConcepts
import SkGlobal.MF
-- statutory corrections (cover/MF): SkGlobal.MF.dated wraps SkGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (SkGlobal.HouseholdConcepts.dated (SkGlobal.CxeConcepts.wrapD SkGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `skglobal`: household output without `--global`; dated global output with `--global`. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SkGlobal.model args
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 incomplete: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

/- Calendar-year 2026 social contributions require a business history for non-stationary cases. -/
def socialHistoryCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.household.year == 2026 && g.household.adults.any (fun a => a.selfEmployment != 0) then
        ["2100 incomplete: 2026 self-employed social contributions assume an existing business, stable prior-year receipts and profit, and ordinary July reassessment; starts, interruptions and extended filing periods require history"] else []) }
def datedSocialHistoryCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := socialHistoryCoverage d.base, years := d.years.map socialHistoryCoverage }

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (datedSocialHistoryCoverage (datedBusinessDisposalCoverage (SkGlobal.HouseholdConcepts.dated (SkGlobal.CxeConcepts.wrapD SkGlobal.MF.dated)))) args
