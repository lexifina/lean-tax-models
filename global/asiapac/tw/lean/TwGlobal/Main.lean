import TwGlobal.Residence
import TwGlobal.Model
import TwGlobal.CxxConcepts
import TwGlobal.Y2026.Model
import TwGlobal.CxeConcepts
import TwGlobal.MF
import TwGlobal.Retirement
import TwGlobal.NhiSupplement
import TwGlobal.EstateFamily
import TwGlobal.HouseholdConcepts
import TwGlobal.AssetTreatmentConcepts
import TwGlobal.Property2025Run
-- statutory corrections (cover/MF): TwGlobal.MF.dated wraps TwGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (TwGlobal.HouseholdConcepts.dated (TwGlobal.CxxConcepts.wrap (TwGlobal.CxeConcepts.wrapD TwGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain TwGlobal.model args
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 incomplete: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

-- residence (G-gfr2-TW, 2026-11-30): TwGlobal.Residence.dated is the outermost layer (非居住者, 所得稅法 第七十三條)
def main (args : List String) : IO UInt32 :=
  TwGlobal.Property2025Run.main legacyMain (TwGlobal.Residence.dated (TwGlobal.AssetTreatmentConcepts.dated (datedBusinessDisposalCoverage (TwGlobal.HouseholdConcepts.dated (TwGlobal.CxxConcepts.wrap (TwGlobal.CxeConcepts.wrapD (TwGlobal.EstateFamily.dated (TwGlobal.NhiSupplement.dated (TwGlobal.Retirement.dated TwGlobal.MF.dated))))))))) args
