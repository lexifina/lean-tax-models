import ThGlobal.ForeignRemitted
import ThGlobal.SsoScope
import ThGlobal.Model
import ThGlobal.CxxConcepts
import ThGlobal.Y2026.Model
import ThGlobal.Cover
import ThGlobal.CxeConcepts
import ThGlobal.HouseholdConcepts
import ThGlobal.MF
import ThGlobal.EntityPitConcepts
-- statutory corrections (cover/MF): ThGlobal.MF.dated wraps ThGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (ThGlobal.HouseholdConcepts.dated (ThGlobal.CxxConcepts.wrap (ThGlobal.CxeConcepts.wrapD ThGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain ThGlobal.model args
-- optional statutory inputs: ThGlobal.Cover (keys absent by default)
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 incomplete: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

/- The generated2026 year plan drops base unsupported notes. Preserve the authored
property receipt and gift assumptions in the final2026 output without changing that plan. -/
def propertyTransferCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  if m.year != "2026" then m else
  { m with unsupported := fun args g => m.unsupported args g ++
      ThGlobal.Property.transferStampUnsupported g ++ ThGlobal.Transfers.unsupported args g }

def datedPropertyTransferCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := propertyTransferCoverage d.base, years := d.years.map propertyTransferCoverage }

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (ThGlobal.ForeignRemitted.dated (ThGlobal.SsoScope.dated (datedPropertyTransferCoverage (ThGlobal.EntityPitConcepts.wrapD (datedBusinessDisposalCoverage (ThGlobal.HouseholdConcepts.dated (ThGlobal.CxxConcepts.wrap (ThGlobal.CxeConcepts.wrapD ThGlobal.SsoScope.beforeConcepts)))))))) args
