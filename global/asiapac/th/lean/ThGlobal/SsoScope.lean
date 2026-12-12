import ThGlobal.MF
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys

/-! Final Social Security Act section4(1)-(3) status for the represented workforce.
The root field takes precedence over a nested household field, including unrecognised
or non-string values. Copy it into the household seen by PIT and all family reruns.
The category describes every represented employee, not a mixed workforce.
OCS s.4, Act4 B.E.2558; both2025/2026; owners/TH/FIXES.md TH05.
"พระราชบัญญัตินี้ไม่ใช้บังคับแก่". No other contribution scheme is inferred. -/

namespace ThGlobal.SsoScope
open TaxKernel TaxKernel.Global Lean

def forward (g : CanonGlobal) : CanonGlobal :=
  if g.companyOnly || !(g.year == 2025 || g.year == 2026) then g else
  match g.raw.getObjVal? TaxKernel.K.«thSsoSection4Category».name with
  | .error _ =>
    -- Keep the declared uniform scope when a concept constructs a separate return.
    let category := (g.household.str? "thSsoSection4Category").getD ""
    if ThTax.section4CategoryExcluded category then
      { g with raw := g.raw.setObjVal! TaxKernel.K.«thSsoSection4Category».name (Json.str category) }
    else g
  | .ok value =>
    let h := g.household.raw.setObjVal! TaxKernel.K.«thSsoSection4Category».name value
    let raw := match g.raw.getObjVal? TaxKernel.K.«household».name with
      | .ok _ => g.raw.setObjVal! TaxKernel.K.«household».name h
      | .error _ => g.raw
    { g with household := { g.household with raw := h }, raw }

/-- Preserve the existing model and each captured concept model; their reruns receive
the same scoped household as the main PIT calculation. -/
def wrap (m : GlobalModel) : GlobalModel :=
  if !(m.year == "2025" || m.year == "2026") then m else
  { m with
    route := fun g => m.route (forward g)
    families := m.families.map (fun f => { f with run := fun args g prev => f.run args (forward g) prev }),
    unsupported := fun args g => m.unsupported args (forward g) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

/-- Install scope before the existing Cover/MF closures are captured, so separately
constructed employee returns also route the root category. Reuse their authored
constructors in the same order; generated country/year models are unchanged. -/
def withExistingLayers (m : GlobalModel) : GlobalModel :=
  ThGlobal.MF.withMF (ThGlobal.Cover.withCover (wrap m))

def beforeConcepts : DatedModel :=
  {
    base := withExistingLayers ThGlobal.dated.base
    years := ThGlobal.dated.years.map withExistingLayers }

end ThGlobal.SsoScope
