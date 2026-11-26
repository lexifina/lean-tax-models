import PlGlobal.HistoricalEmployer
import PlGlobal.CompanyCarRun
import PlGlobal.OtherTaxes2025Run
import PlGlobal.Model
import PlGlobal.CxxConcepts
import PlGlobal.Y2026.Model
import PlGlobal.CxeConcepts
import PlGlobal.HouseholdConcepts
import PlGlobal.MF
-- statutory corrections (cover/MF): PlGlobal.MF.dated wraps PlGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (PlGlobal.HouseholdConcepts.dated (PlGlobal.CxxConcepts.wrap (PlGlobal.CxeConcepts.wrapD PlGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/-- `plglobal`: without `--global` exactly the 1.x exe; with `--global` the dated model (kernel 2.10.0): tax years 2025
(the released model, byte-identical) and 2026 (`PlGlobal.Y2026`), dispatched by each line's tax year and event date. -/
-- 2025 model alone (compat probes): TaxKernel.Global.globalMain legacyMain PlGlobal.model args
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 incomplete: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

def main (args : List String) : IO UInt32 :=
  PlGlobal.OtherTaxes2025Run.main legacyMain (PlGlobal.HistoricalEmployer.dated (datedBusinessDisposalCoverage (PlGlobal.HouseholdConcepts.dated (PlGlobal.CxxConcepts.wrap (PlGlobal.CxeConcepts.wrapD PlGlobal.MF.dated))))) args
