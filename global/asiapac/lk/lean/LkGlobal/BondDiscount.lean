import LkGlobal.HouseholdConcepts

/-!
# Discount accrued on a bond: interest, not a capital gain

Inland Revenue Act No. 24 of 2017 s. 195: "interest" includes "a payment, including a discount or premium, made under a
debt obligation that is not a repayment of capital"; s. 7 (2): investment income includes interest. The discount paid
under a bond is interest at the scale, not a gain on the realisation of an investment asset (the key states the part
of the proceeds that is such a payment).

Record key `disposals[].accruedDiscount`: the part of the proceeds of a bond that is discount or redemption premium
earned over the holding period. It is taken out of the gain of the record (added to its cost) and added to the
household's `interest`, for the 2026 key and later. Without the key nothing changes.
-/

namespace LkGlobal.BondDiscount
open TaxKernel TaxKernel.Global Lean LkGlobal.HouseholdConcepts

def rewrite (g : CanonGlobal) : CanonGlobal :=
  let raws := (arrField g.raw "disposals").toList
  let disc (k : Nat) : Int := max (intField (raws.getD k Json.null) "accruedDiscount") 0
  let total := isum ((List.range raws.length).map disc)
  if total == 0 then g else
  let ds := g.disposals.zipIdx.map fun (x, k) => { x with cost := x.cost + disc k }
  let raws2 := raws.zipIdx.map fun (r, k) => if disc k == 0 then r else r.setObjVal! "cost" (toJson (intField r "cost" + disc k))
  let g1 : CanonGlobal := { g with disposals := ds, raw := g.raw.setObjVal! "disposals" (Json.arr raws2.toArray) }
  withHh g1 (addI (hhJ g1) "interest" total)

def wrap (m : GlobalModel) : GlobalModel :=
  { m with route := fun g => m.route (rewrite g),
           families := m.families.map fun f => { f with run := fun args g prev => f.run args (rewrite g) prev } }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years.map fun m => if (m.year.toNat?.getD 2026) ≥ 2026 then wrap m else m }

end LkGlobal.BondDiscount
