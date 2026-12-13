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
        ["1100 grade C: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

-- residence (G-gfr2b-KR, 2026-11-30): KrGlobal.Residence.dated is the outermost layer (비거주자: 소득세법 제121조 제2항, 제122조, 제156조)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (KrGlobal.Residence.dated (KrGlobal.ForeignIncome.dated (KrGlobal.OwnerLoans.wrapDated KrGlobal.OwnerLoans.params KrGlobal.OwnerLoans.params26 (KrGlobal.CorporateLossInputs.dated (KrGlobal.ReturnCreditInputs.dated (KrGlobal.RefundDetail.dated (KrGlobal.PropertyInputs.dated (KrGlobal.AssetTreatmentConcepts.dated (KrGlobal.ThresholdAssessmentConcepts.dated (datedBusinessDisposalCoverage (KrGlobal.HouseholdConcepts.dated (KrGlobal.CxxConcepts.wrap (KrGlobal.CxeConcepts.wrapD KrGlobal.MF.dated))))))))))))) args

section L057D16
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D16 2026-12-12): household and company lines of 2025 and 2026 holding one home, two homes and land, for
the typed housing-property-tax id `Cover.jbCharges` reads. -/
private def d16Probe : List CanonGlobal :=
  ([2025, 2026].flatMap fun y => ["[{\"kind\":\"home\",\"value\":2000000000}]", "[{\"kind\":\"home\",\"value\":2000000000},{\"kind\":\"home\",\"value\":900000000},{\"kind\":\"land\",\"value\":500000000}]"].flatMap fun a =>
    ["household", "company"].map fun e =>
      s!"\{\"schema\":\"global/2.0\",\"entity\":\"{e}\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":50,\"wages\":90000000}],\"children\":[]},\"assets\":{a},\"company\":\{\"turnover\":1000000000,\"profit\":100000000}}")
  |>.filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

private def d16Models : List GlobalModel :=
  let full := KrGlobal.Residence.dated (KrGlobal.ForeignIncome.dated (KrGlobal.OwnerLoans.wrapDated KrGlobal.OwnerLoans.params KrGlobal.OwnerLoans.params26 (KrGlobal.CorporateLossInputs.dated (KrGlobal.ReturnCreditInputs.dated (KrGlobal.RefundDetail.dated (KrGlobal.PropertyInputs.dated (KrGlobal.AssetTreatmentConcepts.dated (KrGlobal.ThresholdAssessmentConcepts.dated (datedBusinessDisposalCoverage (KrGlobal.HouseholdConcepts.dated (KrGlobal.CxxConcepts.wrap (KrGlobal.CxeConcepts.wrapD KrGlobal.MF.dated))))))))))))
  [KrGlobal.model, KrGlobal.Y2026.model, KrGlobal.Cover.dated.base] ++ KrGlobal.Cover.dated.years ++ [KrGlobal.MF.dated.base] ++ KrGlobal.MF.dated.years ++ [full.base] ++ full.years

-- provenance: property (L057 reviewer D16: on d16Probe the typed housing-property-tax test selects the same charges as the former tax-prefix test on every charge of every family of the base, 2026, Cover, MF and full models, and occurs)
#guard d16Probe.length == 8 && d16Models.all fun m => d16Probe.all fun g =>
  (m.families.flatMap fun f => f.run [] g []).all fun c => c.isId KrGlobal.ChargeIds.HousingPropertyTax == c.tax.startsWith "재산세 (주택"
#guard [KrGlobal.model, KrGlobal.Y2026.model].all fun m => d16Probe.any fun g =>
  (m.families.flatMap fun f => f.run [] g []).any (·.isId KrGlobal.ChargeIds.HousingPropertyTax)

end L057D16
