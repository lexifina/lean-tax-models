import AuGlobal.Residence
import AuGlobal.PreCGTCompanyShare
import AuGlobal.ExitTreatment
import AuGlobal.ShareTreatment
import AuGlobal.Model
import AuGlobal.SupplyTaxConcepts
import AuGlobal.ConsumptionTaxConcepts
import AuGlobal.CxxConcepts
import AuGlobal.Y2026.Model
import AuGlobal.Periods
import AuGlobal.Cover
import AuGlobal.HouseholdConcepts
import AuGlobal.CxeConcepts
import AuGlobal.MF
import AuGlobal.ExciseConcepts
import AuGlobal.AssetTreatmentConcepts
import AuGlobal.OwnerLoans
-- statutory corrections (cover/MF): AuGlobal.MF.dated wraps AuGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (AuGlobal.HouseholdConcepts.dated (AuGlobal.CxxConcepts.wrap (AuGlobal.CxeConcepts.wrapD AuGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain (fun a => do legacyMain a; pure 0) AuGlobal.model args
-- optional statutory inputs: AuGlobal.Cover (keys absent by default)
-- residence (G-gfr2-AU, 2026-11-30): AuGlobal.Residence.dated is the outermost layer (foreign resident individual)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.gainsMain (fun a => do legacyMain a; pure 0) (AuGlobal.Residence.dated (AuGlobal.OwnerLoans.wrapDated AuGlobal.OwnerLoans.params AuGlobal.OwnerLoans.params26 (AuGlobal.PreCGTCompanyShare.dated (AuGlobal.ExitTreatment.dated (AuGlobal.ShareTreatment.dated (AuGlobal.AssetTreatmentConcepts.dated (AuGlobal.ExciseConcepts.dated (AuGlobal.SupplyTaxConcepts.dated (AuGlobal.ConsumptionTaxConcepts.dated 75000 true (AuGlobal.HouseholdConcepts.dated (AuGlobal.CxxConcepts.wrap (AuGlobal.CxeConcepts.wrapD AuGlobal.MF.dated)))))))))))) AuGlobal.periods AuGlobal.headings AuGlobal.gains args

section L057D16
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D16 2026-12-12): household lines of 2025 and 2026 whose adult ceases to be resident that year holding
listed shares with a gain, for the typed CGT event I1 id `ExitTreatment` reads. -/
private def d16Probe : List CanonGlobal :=
  ([2025, 2026].flatMap fun y => [900000, 50000].map fun v =>
    s!"\{\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":50,\"wages\":120000,\"departureDate\":\"{y}-08-01\",\"yearsResident\":10}],\"children\":[]},\"assets\":[\{\"kind\":\"listedShares\",\"value\":{v},\"cost\":20000,\"person\":0}]}")
  |>.filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

private def d16Models : List GlobalModel :=
  let inner := AuGlobal.ShareTreatment.dated (AuGlobal.AssetTreatmentConcepts.dated (AuGlobal.ExciseConcepts.dated (AuGlobal.SupplyTaxConcepts.dated (AuGlobal.ConsumptionTaxConcepts.dated 75000 true (AuGlobal.HouseholdConcepts.dated (AuGlobal.CxxConcepts.wrap (AuGlobal.CxeConcepts.wrapD AuGlobal.MF.dated)))))))
  [AuGlobal.model, AuGlobal.Y2026.model, inner.base] ++ inner.years

-- provenance: property (L057 reviewer D16: on d16Probe the typed CGT event I1 id selects the same charges as the former tax-prefix test on every charge of every family of the base, 2026 and pre-ExitTreatment models, and occurs in 2025 and 2026)
#guard d16Probe.length == 4 && d16Models.all fun m => d16Probe.all fun g =>
  (m.families.flatMap fun f => f.run [] g []).all fun c => c.isId AuGlobal.ChargeIds.CgtEventI1 == c.tax.startsWith "CGT event I1 (ITAA 1997 s. 104-160)"
#guard [2025, 2026].all fun y => (d16Probe.filter (·.year == y)).any fun g =>
  d16Models.any fun m => (m.families.flatMap fun f => f.run [] g []).any (·.isId AuGlobal.ChargeIds.CgtEventI1)

end L057D16
