import LkGlobal.BondDiscount
import LkGlobal.Model
import LkGlobal.Y2026.Model
import LkGlobal.Periods
import LkGlobal.HouseholdConcepts
import LkGlobal.CxeConcepts
import LkGlobal.MF
-- statutory corrections (cover/MF6): LkGlobal.MF.dated wraps LkGlobal.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain LkGlobal.model args
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 incomplete: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.headingMain legacyMain (LkGlobal.BondDiscount.dated (datedBusinessDisposalCoverage (LkGlobal.HouseholdConcepts.dated (LkGlobal.CxeConcepts.wrapD LkGlobal.MF.dated)))) LkGlobal.periods LkGlobal.headings args
