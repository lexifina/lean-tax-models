import FjGlobal.Consumption
import TaxKernel.Global2

/-!
Fiji VAT classification scope, both dated years. VAT Act 1991 s15(1) excludes
exempt supplies; s15(2) zero-rates specified supplies. Schedule1 cls1-3,8-10
and Schedule2 cls10,17,23,31 require facts absent from generic basket categories.
These records are unpriced, not declared exempt. Original words, URLs, hashes,
2024-2026 amendments and conditions: owners/FJ/VAT_REVIEW.md and
owners/FJ/TRANSPORT_VAT_REVIEW.md.
The ordinary dated VAT calculation continues for supported categories.
-/
namespace FjGlobal.VatScope
open TaxKernel TaxKernel.Global

def unpricedGood : Good → Bool
  | .food | .nonAlcoholic | .medicines | .education | .rent | .water
  | .financial | .insurance | .gas | .transport => true
  | _ => false

def unknownBasket (g : CanonGlobal) : Bool :=
  g.consumption.any fun s => unpricedGood s.good && s.amount != 0

def unknownBusiness (g : CanonGlobal) : Bool :=
  g.entity == .company &&
    (g.company.sales ++ g.company.inputs).any (fun s => unpricedGood s.good && s.net != 0)

/-- Domestic supplies use section 15; section 14 governs imports.
Rates and dated allocation are retained. Act 10 of 2025 section 5 changes section 15. -/
def domesticVat : DatedVat :=
  { FjGlobal.Consumption.fjVat with
    periods := FjGlobal.Consumption.fjVat.periods.map fun p =>
      { p with statute := if p.start == none then
          "VAT Act 1991 s. 15 (1) (15 %) to 31 July 2025"
        else
          "VAT Act 1991 s. 15 (1) as amended by Act No. 10 of 2025 s. 5 (12.5 % from 1 August 2025)" } }

/-- Keep each retained basket line together with its original date and extras.
Unclassified business sales or inputs also leave recovery/pro rata unresolved. -/
def wrapVat (f : Family) : Family :=
  if !f.covers.contains .vat then f else
  { f with run := fun _ g _ =>
      let xs := (consumptionX g).filter fun (s, _) => !(unpricedGood s.good && s.amount != 0)
      domesticVat.basketChargesOf g.year xs ++
        (if unknownBusiness g then [] else domesticVat.businessCharges g) }

def scope (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good != .transport && unpricedGood s.good && s.amount != 0) then
    ["5111 VAT classification: generic food, beverage, medicine, education, rent, water, gas, financial or insurance records lack the applicable Schedule1/2 class facts; those basket amounts are unpriced, not statutory zero"] else []) ++
  (if unknownBusiness g then
    ["5111 VAT classification: business sales or inputs include an unresolved Schedule1/2 class; output tax, input recovery and pro rata are unpriced"] else []) ++
  (if g.consumption.any (fun s => s.good == .transport && s.amount != 0) ||
      (g.entity == .company && (g.company.sales ++ g.company.inputs).any
        (fun s => s.good == .transport && s.net != 0)) then
    ["5111 VAT transport: Schedule2 clause10 distinguishes international carriage; route, mode and remitted export earnings are not modelled. Transport amounts and affected business recovery are unpriced, not statutory zero"] else [])

def withScope (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map wrapVat,
    unsupported := fun args g =>
      ((m.unsupported args g).filter fun s =>
        !s.startsWith "zero-rated and exempt items of the principal VAT Act") ++ scope g }

def dated (d : DatedModel) : DatedModel :=
  { d with
    base := withScope d.base,
    years := d.years.map withScope }
end FjGlobal.VatScope
