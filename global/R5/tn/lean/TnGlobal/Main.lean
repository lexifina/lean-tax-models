import TnGlobal.Model
import TnGlobal.CxxConcepts
import TnGlobal.Y2026.Model
import TnGlobal.HouseholdConcepts
import TnGlobal.MF
import TnGlobal.Residence
-- statutory corrections (cover/MF): TnGlobal.MF.dated wraps TnGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (TnGlobal.HouseholdConcepts.dated (TnGlobal.CxxConcepts.wrap TnGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain TnGlobal.model args
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 incomplete: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

-- residence (G-gfr2c-TN, 2026-11-30): TnGlobal.Residence.dated is the outermost layer (non-resident: Code IRPP/IS art. 52 I c, c bis, II 1, II ter)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (TnGlobal.Residence.dated (datedBusinessDisposalCoverage (TnGlobal.HouseholdConcepts.dated (TnGlobal.CxxConcepts.wrap TnGlobal.MF.dated)))) args
