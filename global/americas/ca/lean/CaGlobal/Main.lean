import CaGlobal.HistoricalEmployer
import CaGlobal.SharedWiring
import CaGlobal.BcTransferRun
import CaGlobal.EmploymentBenefits
import CaGlobal.Model
import CaGlobal.CxxConcepts
import CaGlobal.Y2026.Model
import CaGlobal.HouseholdConcepts
import CaGlobal.CxeConcepts
import CaGlobal.MF
import CaGlobal.BenefitConditions
import CaGlobal.OwnerLoans
import CaGlobal.Residence
-- statutory corrections (cover/MF): CaGlobal.MF.dated wraps CaGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (CaGlobal.HouseholdConcepts.dated (CaGlobal.CxxConcepts.wrap (CaGlobal.CxeConcepts.wrapD CaGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- residence (G-gfr2b-CA, 2026-11-30): CaGlobal.Residence.dated is the outermost layer (non-resident: ITA ss. 115, 118.94, 212; Taxation Act, 2007 ss. 4, 10.1, 20 (9), 21.1, 24)
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CaGlobal.model args
def main (args : List String) : IO UInt32 :=
  CaGlobal.BcTransferRun.main legacyMain (CaGlobal.Residence.dated (CaGlobal.OwnerLoans.wrapDated CaGlobal.OwnerLoans.params CaGlobal.OwnerLoans.params26 (CaGlobal.HistoricalEmployer.dated (CaGlobal.BenefitConditions.dated (CaGlobal.SharedWiring.dated (CaGlobal.EmploymentBenefits.dated (CaGlobal.HouseholdConcepts.dated (CaGlobal.CxxConcepts.wrap (CaGlobal.CxeConcepts.wrapD CaGlobal.MF.dated))))))))) args

section L057D16
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D16 2026-12-12): company lines of 2025 and 2026 (CCPC-sized and large profit, a trust) with payments
abroad of every kind, with and without the arm's-length / coupon-stripping keys `Cover` reads. -/
private def d16Probe : List CanonGlobal :=
  ([2025, 2026].flatMap fun y => ["", ",\"armsLength\":true", ",\"armsLength\":false,\"couponStrippingArrangement\":true"].flatMap fun k =>
    ["", ",\"entityKind\":\"trust\""].map fun t =>
      s!"\{\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":{y},\"id\":\"p\"{t},\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40}],\"children\":[]},\"company\":\{\"turnover\":5000000,\"profit\":800000,\"payroll\":300000,\"employees\":5,\"paymentsAbroad\":[\{\"kind\":\"interest\",\"amount\":10000{k}},\{\"kind\":\"royalty\",\"amount\":10000},\{\"kind\":\"services\",\"amount\":10000{k}},\{\"kind\":\"dividend\",\"amount\":10000},\{\"kind\":\"rent\",\"amount\":10000}]}}")
  |>.filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

private def d16Models : List GlobalModel :=
  let inner := CaGlobal.MF.dated
  let full := CaGlobal.Residence.dated (CaGlobal.OwnerLoans.wrapDated CaGlobal.OwnerLoans.params CaGlobal.OwnerLoans.params26 (CaGlobal.HistoricalEmployer.dated (CaGlobal.BenefitConditions.dated (CaGlobal.SharedWiring.dated (CaGlobal.EmploymentBenefits.dated (CaGlobal.HouseholdConcepts.dated (CaGlobal.CxxConcepts.wrap (CaGlobal.CxeConcepts.wrapD CaGlobal.MF.dated))))))))
  [CaGlobal.model, CaGlobal.Y2026.model, inner.base] ++ inner.years ++ [full.base] ++ full.years

-- provenance: property (L057 reviewer D16: on d16Probe the typed Part XIII and Ontario CIT tests select the same charges as the former text tests ("Part XIII tax"; tax prefix "Ontario" within the 1200 family) on every charge of every family of the base, 2026, MF and full models, and each occurs (the no-rule placeholder included))
#guard d16Probe.length == 12 && d16Models.all fun m => d16Probe.all fun g =>
  (m.families.flatMap fun f => f.run [] g []).all fun ch => CaGlobal.ChargeIds.isPartXiii ch == (ch.tax == "Part XIII tax")
#guard d16Probe.all fun g => (CaGlobal.Corporate.citF.run [] g []).all fun ch =>
  ch.isId CaGlobal.ChargeIds.OntarioCorporateIncomeTax == ch.tax.startsWith "Ontario"
#guard let cs := d16Probe.flatMap fun g => d16Models.flatMap fun m => m.families.flatMap fun f => f.run [] g []
  cs.any (·.isId CaGlobal.ChargeIds.PartXiii) && cs.any (·.isId noWhtRuleId) && cs.any (·.isId CaGlobal.ChargeIds.OntarioCorporateIncomeTax)

/-- L057 (reviewer D16): household lines of 2025 and 2026 (Ontario; Nova Scotia and Quebec at 31 December; with a
security-option benefit and a standby benefit) for the Ontario Health Premium id `HouseholdConcepts` reads. -/
private def d16OhpProbe : List CanonGlobal :=
  ([2025, 2026].flatMap fun y => ["", ",\"province\":\"NS\"", ",\"province\":\"QC\"", ",\"region\":\"ON\""].flatMap fun r =>
    [40000, 250000].map fun w =>
      s!"\{\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40,\"wages\":{w},\"securityOptionBenefit\":20000,\"automobileStandbyBenefit\":3000}],\"children\":[]{r}}}")
  |>.filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

-- provenance: property (L057 reviewer D16: on d16OhpProbe the typed Ontario Health Premium test selects the same charges as the former text test on every PIT (pitCharges) and family charge of the base, 2026, MF and full models, and occurs)
#guard d16OhpProbe.length == 16 && d16Models.all fun m => d16OhpProbe.all fun g =>
  (m.pitCharges (m.pit [] (m.route g)) ++ m.families.flatMap fun f => f.run [] g []).all fun c =>
    c.isId CaGlobal.ChargeIds.ohp == (c.tax == "OntarioHealthPremium")
#guard d16OhpProbe.any fun g => [CaGlobal.model, CaGlobal.Y2026.model].any fun m => (m.pitCharges (m.pit [] (m.route g))).any (·.isId CaGlobal.ChargeIds.ohp)

end L057D16
