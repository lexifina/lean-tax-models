import GaGlobal.Place
import GaGlobal.Other
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Gabon 2025: scope of the one modelled patente tariff

CGI 2025 art. 252-256 and the table after art. 271; the Libreville/Port-Gentil
architect/design-office row, more than two employees, is 170,000 FCFA. Other
professions, places, multiple establishments and exemptions require their own
facts and rates. The scope fact also certifies a first-quarter activity, one
establishment, no competing trade and no exemption. The 2026 year has a separate
patente family.
-/

namespace GaGlobal
open TaxKernel TaxKernel.Global

/-- CGI 2025 art. 254: a company whose only patentable activity is mining. -/
def patenteSoleMining25 (g : CanonGlobal) : Bool :=
  let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Lean.Json.null
  g.year == 2025 && g.entity == .company && TaxKernel.K.«gaPatenteSoleMiningOperator».bool cj

def patenteArchitectScope25 (g : CanonGlobal) : Bool :=
  let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Lean.Json.null
  g.year == 2025 && g.entity == .company && !patenteSoleMining25 g &&
    TaxKernel.K.«gaArchitectOfficeScopeConfirmed».bool cj &&
    g.company.employees > 2 &&
    (GaGlobal.GaPlace.ofText g.company.region == GaGlobal.GaPlace.libreville || GaGlobal.GaPlace.ofText g.company.region == GaGlobal.GaPlace.portGentil)

def scopedPatente : Family :=
  { patente with run := fun args g prev =>
      if patenteArchitectScope25 g then patente.run args g prev else [] }

def patenteScopeNotes (g : CanonGlobal) : List String :=
  let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Lean.Json.null
  if patenteSoleMining25 g && TaxKernel.K.«gaArchitectOfficeScopeConfirmed».bool cj then
    ["2025 patente: conflicting sole-mining and architect-office facts; not computed"]
  else if patenteSoleMining25 g then []
  else if g.year == 2025 && g.entity == .company && !patenteArchitectScope25 g then
    ["2025 patente: profession, establishment, place or eligibility outside the modelled architect/design-office row; not computed"]
  else []

end GaGlobal
