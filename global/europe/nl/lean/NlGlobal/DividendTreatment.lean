import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Deductible domestic dividend amounts

Wet Vpb 1969 art.13(17)(a), identical in the held 2025 and 2026 versions:
"De deelnemingsvrijstelling is niet van toepassing ... voor zover ... rechtens dan
wel in feite direct of indirect in aftrek kunnen worden gebracht op de grondslag
van een naar de winst geheven belasting". Article13(2)(a): "ten minste 5%".
https://wetten.overheid.nl/BWBR0002672/2025-07-01
https://wetten.overheid.nl/BWBR0002672/2026-01-01

The existing dividendsDeductibleAtSource amount declares this statutory fact.
Profit already includes received dividends. Remove the deductible portion only
from the amount eligible for participation relief, leaving profit unchanged.
This domestic bucket has no foreignDividendsReceived. Foreign relief and allocation
between mixed buckets require the shared engine's conditions and are not resolved here.
No generated source or generator input is changed by this layer.
-/
namespace NlGlobal.DividendTreatment
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def deductible (g : CanonGlobal) : Int :=
  min (pos g.company.dividendsReceived) (pos (TaxKernel.K.«dividendsDeductibleAtSource».int (companyJ g)))
def foreignAmount (g : CanonGlobal) : Int := pos (TaxKernel.K.«foreignDividendsReceived».int (companyJ g))
def inScope (g : CanonGlobal) : Bool :=
  g.entity == .company && (g.year == 2025 || g.year == 2026) &&
  decide (0 < deductible g && 500 ≤ g.company.participationBp)
def active (g : CanonGlobal) : Bool := inScope g && foreignAmount g == 0

def adjusted (g : CanonGlobal) : CanonGlobal :=
  let remaining := g.company.dividendsReceived - deductible g
  let co := (companyJ g).setObjVal! TaxKernel.K.«dividendsReceived».name (toJson remaining)
  -- The amount has already been excluded from relief; nested layers must not subtract it again.
  let co := co.setObjVal! TaxKernel.K.«dividendsDeductibleAtSource».name (toJson (0 : Int))
  { g with company := { g.company with dividendsReceived := remaining },
           raw := g.raw.setObjVal! TaxKernel.K.«company».name co }

def wrapFamily (f : Family) : Family :=
  { f with run := fun args g previous =>
      if active g && f.covers.contains .cit then
        let original := f.run args g previous
        let changed := f.run args (adjusted g) previous
        original.filter (fun c => c.oecd != .cit) ++
          (changed.filter (fun c => c.oecd == .cit)).map (fun c =>
            { c with statute := c.statute ++ "; Wet Vpb 1969 art.13(17)(a): declared deductible domestic dividend portion remains taxable" })
      else f.run args g previous }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily,
           unsupported := fun args g => m.unsupported args g ++
             (if inScope g && 0 < foreignAmount g then
               ["1200: deductible distributions with foreign-source dividends require foreign-relief conditions and domestic/foreign allocation not computed by the domestic dividend adjustment"]
              else []) }
def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }
end NlGlobal.DividendTreatment
