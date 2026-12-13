import BrGlobal.Residence
import BrGlobal.SharedWiring
import BrGlobal.Model
import BrGlobal.CxxConcepts
import BrGlobal.Y2026.Model
import BrGlobal.CxeConcepts
import BrGlobal.HouseholdConcepts
import BrGlobal.MF
-- statutory corrections (cover/MF): BrGlobal.MF.dated wraps BrGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (BrGlobal.HouseholdConcepts.dated (BrGlobal.CxxConcepts.wrap (BrGlobal.CxeConcepts.wrapD BrGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain BrGlobal.model args
-- residence (G-gfr2-BR, 2026-11-30): BrGlobal.Residence.dated is the outermost layer (residente no exterior)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (BrGlobal.Residence.dated (BrGlobal.SharedWiring.dated (BrGlobal.HouseholdConcepts.dated (BrGlobal.CxxConcepts.wrap (BrGlobal.CxeConcepts.wrapD BrGlobal.MF.dated))))) args

section L057D16
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D16 2026-12-12): company lines of 2025 and 2026 (lucro real, lucro presumido by key and by flag, with
payments abroad of each kind) for the typed IRPJ / CSLL ids of `BrGlobal.ChargeIds`. -/
private def d16Probe : List CanonGlobal :=
  ([2025, 2026].flatMap fun y => ["", ",\"regime\":\"lucroPresumido\"", ",\"flags\":[\"lucroPresumido\"]"].flatMap fun r =>
    [100000, 3000000].map fun pr =>
      s!"\{\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40}],\"children\":[]},\"company\":\{\"turnover\":{pr * 10},\"profit\":{pr},\"payroll\":200000,\"employees\":3{r},\"paymentsAbroad\":[\{\"kind\":\"interest\",\"amount\":10000},\{\"kind\":\"royalty\",\"amount\":10000},\{\"kind\":\"services\",\"amount\":10000},\{\"kind\":\"dividend\",\"amount\":10000}]}}")
  |>.filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

private def d16Models : List GlobalModel :=
  let inner := BrGlobal.MF.dated
  let full := BrGlobal.Residence.dated (BrGlobal.SharedWiring.dated (BrGlobal.HouseholdConcepts.dated (BrGlobal.CxxConcepts.wrap (BrGlobal.CxeConcepts.wrapD BrGlobal.MF.dated))))
  [BrGlobal.model, BrGlobal.Y2026.model, inner.base] ++ inner.years ++ [full.base] ++ full.years

-- provenance: property (L057 reviewer D16: on d16Probe the typed IRPJ / CSLL tests select the same charges as the former tax-text tests ("IRPJ", "CSLL") on every charge of every family of the base, 2026, inner (MF) and fully wrapped models, and every id occurs)
#guard d16Probe.length == 12 && d16Models.all fun m => d16Probe.all fun g =>
  (m.families.flatMap fun f => f.run [] g []).all fun ch =>
    BrGlobal.ChargeIds.isIrpj ch == (ch.tax == "IRPJ") && BrGlobal.ChargeIds.isCsll ch == (ch.tax == "CSLL")
#guard let cs := d16Probe.flatMap fun g => d16Models.flatMap fun m => m.families.flatMap fun f => f.run [] g []
  cs.any (·.isId AmerCommon.corpCitId) && cs.any (·.isId BrGlobal.ChargeIds.irpjPresumido) && cs.any (·.isId BrGlobal.ChargeIds.csll)

end L057D16
