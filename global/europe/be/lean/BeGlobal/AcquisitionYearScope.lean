import BeGlobal.Model
import BeGlobal.Y2026.FinancialGains
import TaxKernel.Keys
import TaxKernel.KeyRead
import BeGlobal.FamilyIds

/-! National Belgium, income2026. CIR92 art102§4 uses the31December2025
reference basis for assets acquired before2026; art95/1 preserves acquisition
date and cost for the stated fund reorganisations. An explicitly older or
inconsistent acquisition field cannot establish the existing post2025 route.
This layer does not calculate a reference value, rollover entitlement or tax
for an unclassified holding. Generated annual modules and their inputs remain
unchanged. Original words, versions, URLs and hashes: SG1/BE financial scope.
-/
namespace BeGlobal.AcquisitionYearScope
open TaxKernel TaxKernel.Global Lean

def excluded (g : CanonGlobal) : Bool :=
  if !BeGlobal.Y2026.ordinaryListedGainReady g then false else
  match g.disposals with
  | [d] =>
    let j := (TaxKernel.K.«disposals».arr g.raw).getD 0 Json.null
    let acquired := TaxKernel.K.«acquiredDate».str j
    let purchased := TaxKernel.K.«purchaseDate».str j
    (d.acquiredYear != 0 && d.acquiredYear != 2026) ||
      (acquired != "" && dateYear? acquired != some 2026) ||
      (purchased != "" && dateYear? purchased != some 2026)
  | _ => false

def family (f : Family) : Family :=
  if f.id != some BeGlobal.FamilyIds.fam11002026OrdinaryListedShareFinancialG then f else
  { f with run := fun args g previous =>
      if excluded g then [] else f.run args g previous }

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2026 then m else
  { m with
    families := m.families.map family
    unsupported := fun args g =>
      if excluded g then
        (m.unsupported args g).filter (fun s =>
          !s.startsWith "1100 ordinary listed-share financial gain:") ++
        ["1100 listed-share financial gain: supplied acquisition year/date fields do not consistently establish acquisition in2026. CIR92art102§4 requires the pre2026 reference-basis branch; art95/1 can preserve an earlier date/cost on qualifying fund reorganisations. Automatic post2025 acquisition-cost treatment is not computed; ordinary income and other assessments are retained. Acquisition proof, actual fiscal reference value, rollover status and other holding profiles require separate classification."]
      else m.unsupported args g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end BeGlobal.AcquisitionYearScope
