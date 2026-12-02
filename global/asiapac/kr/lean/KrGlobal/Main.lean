import KrGlobal.CorporateLossInputs
import KrGlobal.ReturnCreditInputs
import KrGlobal.RefundDetail
import KrGlobal.PropertyInputs
import KrGlobal.Model
import KrGlobal.ForeignIncome
import KrGlobal.CxxConcepts
import KrGlobal.Y2026.Model
import KrGlobal.Cover
import KrGlobal.CxeConcepts
import KrGlobal.HouseholdConcepts
import KrGlobal.MF
import KrGlobal.ThresholdAssessmentConcepts
import KrGlobal.AssetTreatmentConcepts
import KrGlobal.OwnerLoans
import KrGlobal.Residence
-- statutory corrections (cover/MF): KrGlobal.MF.dated wraps KrGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (KrGlobal.HouseholdConcepts.dated (KrGlobal.CxxConcepts.wrap (KrGlobal.CxeConcepts.wrapD KrGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain KrGlobal.model args
-- optional statutory inputs: KrGlobal.Cover (keys absent by default)
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 incomplete: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

-- residence (G-gfr2b-KR, 2026-11-30): KrGlobal.Residence.dated is the outermost layer (비거주자: 소득세법 제121조 제2항, 제122조, 제156조)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (KrGlobal.Residence.dated (KrGlobal.ForeignIncome.dated (KrGlobal.OwnerLoans.wrapDated KrGlobal.OwnerLoans.params KrGlobal.OwnerLoans.params26 (KrGlobal.CorporateLossInputs.dated (KrGlobal.ReturnCreditInputs.dated (KrGlobal.RefundDetail.dated (KrGlobal.PropertyInputs.dated (KrGlobal.AssetTreatmentConcepts.dated (KrGlobal.ThresholdAssessmentConcepts.dated (datedBusinessDisposalCoverage (KrGlobal.HouseholdConcepts.dated (KrGlobal.CxxConcepts.wrap (KrGlobal.CxeConcepts.wrapD KrGlobal.MF.dated))))))))))))) args
