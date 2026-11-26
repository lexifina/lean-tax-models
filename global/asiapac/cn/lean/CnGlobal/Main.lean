import CnGlobal.Model
import CnGlobal.Y2026.Model
import CnGlobal.Cover
import CnGlobal.CxeConcepts
import CnGlobal.HouseholdConcepts
import CnGlobal.MF
-- statutory corrections (cover/MF6): CnGlobal.MF.dated wraps CnGlobal.Cover.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CnGlobal.model args
-- optional statutory inputs: CnGlobal.Cover.dated (CnGlobal.dated plus rules read only from keys absent by default)
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 incomplete: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

def qualificationDiagnostics (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if CnGlobal.Qualification.hasHigh g then CnGlobal.Qualification.diagnostic "high-technology qualification" (CnGlobal.Qualification.high g) else []) ++
      (if CnGlobal.Qualification.hasSmall g then CnGlobal.Qualification.diagnostic "business qualification" (CnGlobal.Qualification.small g (CnGlobal.Corporate.base.taxableProfit g.company)) else []) }

def qualificationDated (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := qualificationDiagnostics d.base, years := d.years.map qualificationDiagnostics }

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (qualificationDated (datedBusinessDisposalCoverage (CnGlobal.HouseholdConcepts.dated (CnGlobal.CxeConcepts.wrapD CnGlobal.MF.dated)))) args
