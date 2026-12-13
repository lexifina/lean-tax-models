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
        ["1100 grade C: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.headingMain legacyMain (LkGlobal.BondDiscount.dated (datedBusinessDisposalCoverage (LkGlobal.HouseholdConcepts.dated (LkGlobal.CxeConcepts.wrapD LkGlobal.MF.dated)))) LkGlobal.periods LkGlobal.headings args

section L057D16
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D16 2026-12-12): household lines of 2025 and 2026 with capital gains (household field, adult field and
a trust record) for the typed surtax id `Req53TrustCgt.aggregateGainCharges` reads. -/
private def d16Probe : List CanonGlobal :=
  ([2025, 2026].flatMap fun y => [",\"capitalGains\":1000000", ",\"capitalGains\":1000000,\"trustCgt\":{\"gain\":1000000,\"schedule\":\"ordinary\"}", ""].map fun k =>
    s!"\{\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40,\"wages\":3000000,\"capitalGains\":500000}],\"children\":[]{k}}}")
  |>.filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

private def d16Models : List GlobalModel :=
  let inner := LkGlobal.HouseholdConcepts.dated (LkGlobal.CxeConcepts.wrapD LkGlobal.MF.dated)
  let full := LkGlobal.BondDiscount.dated (datedBusinessDisposalCoverage inner)
  [LkGlobal.model, LkGlobal.Y2026.model, LkGlobal.MF.dated.base] ++ LkGlobal.MF.dated.years ++ [inner.base] ++ inner.years ++ [full.base] ++ full.years

-- provenance: property (L057 reviewer D16: on d16Probe the typed surtax test selects the same charges as the former text test on every charge of the PIT line (legacyCharges) and of every family of the base, 2026, MF, inner and full models, and the surtax line occurs under the base and the 2026 model)
#guard d16Probe.length == 6 && d16Models.all fun m => d16Probe.all fun g =>
  (m.pitCharges (m.pit [] (m.route g)) ++ m.families.flatMap fun f => f.run [] g []).all fun c =>
    c.isId LkGlobal.Y2026.Req53TrustCgt.gainsSurtaxId == (c.tax == "gainsInvestmentAssets10")
#guard [LkGlobal.model, LkGlobal.Y2026.model].all fun m => d16Probe.any fun g =>
  (m.pitCharges (m.pit [] (m.route g))).any (·.isId LkGlobal.Y2026.Req53TrustCgt.gainsSurtaxId)

end L057D16
