import DeGlobal.LegacyAssessment
import DeGlobal.CapitalElection
import DeGlobal.IncomeRecords
import DeGlobal.StandaloneEstate
import DeGlobal.Model
import DeGlobal.EstateComponents
import DeGlobal.CxxConcepts
import DeGlobal.Y2026.Model
import DeGlobal.Cover
import DeGlobal.HouseholdConcepts
import DeGlobal.CxeConcepts
import DeGlobal.MF
import DeGlobal.MinijobLevies
import DeGlobal.TradeLosses
import DeGlobal.IncomeCharacterConcepts
import DeGlobal.AssetTreatmentConcepts
import DeGlobal.OwnerLoans
-- statutory corrections (cover/MF6): DeGlobal.MF.dated wraps DeGlobal.Cover.dated; concept layers build on it (MF3 order)

-- 2025 model (compat probes): TaxKernel.Global.globalMain (fun a => do legacyMain a; pure 0) DeGlobal.fullModel args
/-- `deglobal`: without `--global` household assessment with explicit 2025/2026 dispatch; with `--global` kernel 2.10 dated model (2025, 2026). -/
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 incomplete: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

def main (args : List String) : IO UInt32 :=
  DeGlobal.StandaloneEstate.main (fun a => do DeGlobal.LegacyAssessment.main a; pure 0) (DeGlobal.OwnerLoans.wrapDated DeGlobal.OwnerLoans.params DeGlobal.OwnerLoans.params26 (DeGlobal.CapitalElection.dated (DeGlobal.IncomeRecords.dated (DeGlobal.EstateComponents.dated (DeGlobal.TradeLosses.dated (DeGlobal.AssetTreatmentConcepts.dated (DeGlobal.IncomeCharacterConcepts.dated (DeGlobal.MinijobLevies.dated (datedBusinessDisposalCoverage (DeGlobal.HouseholdConcepts.dated (DeGlobal.CxxConcepts.wrap (DeGlobal.CxeConcepts.wrapD DeGlobal.MF.dated)))))))))))) args
