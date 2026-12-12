import IeGlobal.OwnerLoans
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Loss on shares reacquired within four weeks

Taxes Consolidation Act 1997 s. 581 (3): "Where a loss accrues to a person on the disposal of shares and such person
reacquires shares of the same class within 4 weeks after the disposal, that loss shall not be allowable under section
538 or 546 otherwise than by deduction from a chargeable gain accruing to such person on the disposal of the shares
reacquired; but, if the quantity of shares so reacquired is less than the quantity so disposed of, such proportion of
the loss shall be allowable under section 538 or 546 as bears the same proportion to the loss on the disposal as the
quantity not reacquired bears to the quantity disposed of."

Record keys `disposals[].reacquiredWithinFourWeeks` (true) and `disposals[].reacquiredShareBp` (part of the quantity
reacquired, in basis points; 10 000 when absent). The ring-fenced part of the loss of such a record is taken out of the
year's computation (it stays available only against the later gain on the reacquired shares, which is not an input).
Without the key nothing changes.
-/

namespace IeGlobal.Reacquired
open TaxKernel TaxKernel.Global Lean

def rewrite (g : CanonGlobal) : CanonGlobal :=
  let raws := (TaxKernel.K.«disposals».arr g.raw).toList
  let fenced (k : Nat) (gain : Int) : Int :=
    let r := raws.getD k Json.null
    if TaxKernel.K.«reacquiredWithinFourWeeks».bool r && gain < 0 then
      (0 - gain) * (min 10000 (max 0 (TaxKernel.K.«reacquiredShareBp».int r 10000))) / 10000
    else 0
  let ds := g.disposals.zipIdx.map fun (x, k) => { x with cost := x.cost - fenced k x.gain }
  if ds.zip g.disposals |>.all (fun (a, b) => a.cost == b.cost) then g else
  let raws2 := (raws.zip (ds.zip g.disposals)).map fun (r, a, b) =>
    if a.cost == b.cost then r else r.setObjVal! TaxKernel.K.«cost».name (toJson (TaxKernel.K.«cost».int r - (b.cost - a.cost)))
  { g with disposals := ds, raw := g.raw.setObjVal! TaxKernel.K.«disposals».name (Json.arr raws2.toArray) }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with route := fun g => m.route (rewrite g),
           families := m.families.map fun f => { f with run := fun args g prev => f.run args (rewrite g) prev } }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years.map fun m => if (m.year.toNat?.getD 2026) ≥ 2026 then wrap m else m }

end IeGlobal.Reacquired
