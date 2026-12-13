import JpGlobal.Residence
import JpGlobal.DepartureAssetScope
import JpGlobal.AnnualDeclaredShareIncome
import JpGlobal.AnnualShareBalance
import JpGlobal.DepartureResidenceScope
import JpGlobal.Model
import JpGlobal.ForeignIncome
import JpGlobal.SmallCorporations
import JpGlobal.DepartureTaxPrecision
import JpGlobal.CxxConcepts
import JpGlobal.Y2026.Model
import JpGlobal.Cover
import JpGlobal.HouseholdConcepts
import JpGlobal.CxeConcepts
import JpGlobal.MF
import JpGlobal.ThresholdAssessmentConcepts
import JpGlobal.AssetTreatmentConcepts
import JpGlobal.OwnerLoans
-- statutory corrections (cover/MF): JpGlobal.MF.dated wraps JpGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (JpGlobal.HouseholdConcepts.dated (JpGlobal.CxxConcepts.wrap (JpGlobal.CxeConcepts.wrapD JpGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain JpGlobal.model args
-- optional statutory inputs: JpGlobal.Cover (keys absent by default)
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 grade C: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

-- Supply ordinary-company size, parent and period facts to all active families.
def modelWithStatutoryCompanyFacts : TaxKernel.Global.DatedModel :=
  (JpGlobal.SmallCorporations.dated (JpGlobal.AssetTreatmentConcepts.dated (JpGlobal.ThresholdAssessmentConcepts.dated (datedBusinessDisposalCoverage (JpGlobal.HouseholdConcepts.dated (JpGlobal.CxxConcepts.wrap (JpGlobal.CxeConcepts.wrapD JpGlobal.MF.dated)))))))

-- residence (G-gfr2-JP, 2026-11-30): JpGlobal.Residence.dated is the outermost layer (非居住者, 所得税法 第百六十四条)
def main (args : List String) : IO UInt32 :=
  let householdMain := if args.contains "--oecd" || args.contains "--premium" then legacyMain else JpTax26R.legacyMain
  TaxKernel.Global.datedMain householdMain (JpGlobal.OwnerLoans.wrapDated JpGlobal.OwnerLoans.params JpGlobal.OwnerLoans.params26 (JpGlobal.Residence.dated (JpGlobal.ForeignIncome.dated (JpGlobal.AnnualDeclaredShareIncome.dated args (JpGlobal.AnnualShareBalance.dated (JpGlobal.DepartureAssetScope.dated (JpGlobal.DepartureResidenceScope.dated (JpGlobal.DepartureTaxPrecision.dated modelWithStatutoryCompanyFacts)))))))) args

section L057D16
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D16 2026-12-12): household lines of 2025 and 2026 whose adult leaves Japan that year holding listed shares
above the ¥100 million threshold with a gain (and one below it), for the typed departure-tax id. -/
private def d16Probe : List CanonGlobal :=
  ([2025, 2026].flatMap fun y => [200000000, 50000000].map fun v =>
    s!"\{\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":50,\"wages\":8000000,\"departureDate\":\"{y}-08-01\",\"yearsResident\":10}],\"children\":[]},\"assets\":[\{\"kind\":\"listedShares\",\"value\":{v},\"cost\":20000000,\"person\":0}]}")
  |>.filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

private def d16Models : List GlobalModel :=
  let full := JpGlobal.OwnerLoans.wrapDated JpGlobal.OwnerLoans.params JpGlobal.OwnerLoans.params26 (JpGlobal.Residence.dated (JpGlobal.ForeignIncome.dated (JpGlobal.AnnualDeclaredShareIncome.dated [] (JpGlobal.AnnualShareBalance.dated (JpGlobal.DepartureAssetScope.dated (JpGlobal.DepartureResidenceScope.dated (JpGlobal.DepartureTaxPrecision.dated modelWithStatutoryCompanyFacts)))))))
  [JpGlobal.model, JpGlobal.Y2026.model, modelWithStatutoryCompanyFacts.base] ++ modelWithStatutoryCompanyFacts.years ++ [full.base] ++ full.years

-- provenance: property (L057 reviewer D16: on d16Probe the typed departure-tax id selects the same charges as the former tax-prefix test on every charge of every family of the base, 2026, pre-Departure and full models, every charge carrying it has a "departure " event (so DepartureTaxPrecision's former event test is implied), and it occurs in 2025 and 2026)
#guard d16Probe.length == 4 && d16Models.all fun m => d16Probe.all fun g =>
  (m.families.flatMap fun f => f.run [] g []).all fun c =>
    c.isId JpGlobal.ChargeIds.DepartureTax == c.tax.startsWith "国外転出時課税" && (!c.isId JpGlobal.ChargeIds.DepartureTax || c.event.startsWith "departure ")
#guard [2025, 2026].all fun y => (d16Probe.filter (·.year == y)).any fun g =>
  (modelWithStatutoryCompanyFacts.base.families ++ modelWithStatutoryCompanyFacts.years.flatMap (·.families)).any fun f => (f.run [] g []).any (·.isId JpGlobal.ChargeIds.DepartureTax)

end L057D16
