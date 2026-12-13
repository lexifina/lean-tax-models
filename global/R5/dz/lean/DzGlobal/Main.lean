import DzGlobal.Model
import DzGlobal.CxxConcepts
import DzGlobal.Y2026.Model
import DzGlobal.MF
import DzGlobal.Residence
-- statutory corrections (cover/MF): DzGlobal.MF.dated wraps DzGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (DzGlobal.CxxConcepts.wrap DzGlobal.MF.dated); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain DzGlobal.model args
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 grade C: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

-- residence (G-gfr2c-DZ, 2026-11-30): DzGlobal.Residence.dated is the outermost layer (non-domiciled individual: dividends 15 %, CIDTA art. 104 III)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (DzGlobal.Residence.dated (datedBusinessDisposalCoverage (DzGlobal.CxxConcepts.wrap DzGlobal.MF.dated))) args

section L057D16
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D16 2026-12-12): household lines of 2025 and 2026 with dividends (resident; non-resident by the household key) for the
typed dividend-withholding id `Residence.isDivLine` reads. -/
private def d16Probe : List CanonGlobal :=
  ([2025, 2026].flatMap fun y => ["", ",\"resident\":false", ",\"taxResident\":false"].map fun r =>
    s!"\{\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40,\"wages\":600000,\"dividends\":200000}],\"children\":[],\"dividends\":200000{r}},\"incomes\":[\{\"kind\":\"dividend\",\"amount\":100000}]}")
  |>.filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

private def d16Models : List GlobalModel :=
  let inner := datedBusinessDisposalCoverage (DzGlobal.CxxConcepts.wrap DzGlobal.MF.dated)
  let full := DzGlobal.Residence.dated inner
  [DzGlobal.MF.dated.base] ++ DzGlobal.MF.dated.years ++ [inner.base] ++ inner.years ++ [full.base] ++ full.years

-- provenance: property (L057 reviewer D16: on d16Probe the typed dividend-withholding test selects the same charges as the former tax-prefix test on every charge of every family of the MF, pre-Residence and full models, and occurs in 2025 and 2026)
#guard d16Probe.length == 6 && d16Models.all fun m => d16Probe.all fun g =>
  (m.families.flatMap fun f => f.run [] g []).all fun c =>
    DzGlobal.Residence.isDivLine c == (c.oecd == .pit && c.tax.startsWith "IRG retenue libératoire sur les dividendes")
#guard [2025, 2026].all fun y => (d16Probe.filter (·.year == y)).any fun g =>
  (DzGlobal.MF.dated.base.families ++ DzGlobal.MF.dated.years.flatMap (·.families)).any fun f => (f.run [] g []).any DzGlobal.Residence.isDivLine

end L057D16
