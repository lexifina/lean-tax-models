import KeGlobal.Model
import KeGlobal.Y2026.Model
import KeGlobal.Cover
import KeGlobal.MF
import KeGlobal.CxeConcepts
import KeGlobal.HouseholdConcepts
-- statutory corrections (cover/MF): KeGlobal.MF.dated wraps KeGlobal.Cover.dated; further layers build on KeGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain KeGlobal.model args
-- optional statutory inputs: KeGlobal.Cover (keys absent by default)
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 incomplete: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (datedBusinessDisposalCoverage (KeGlobal.HouseholdConcepts.dated (KeGlobal.CxeConcepts.wrapD KeGlobal.MF.dated))) args
