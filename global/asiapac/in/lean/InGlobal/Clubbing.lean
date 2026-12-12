import InGlobal.HouseholdConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Income from assets given to the spouse (clubbing)

Income-tax Act, 2025 s. 99 (1) (a) (ii): "The total income of any individual, for a tax year, shall include the income
arising directly or indirectly,–– (a) to the spouse of such individual,— ... (ii) from assets transferred directly or
indirectly to him or her by such individual otherwise than for adequate consideration or in connection with an
agreement to live apart".

An `incomes[]` record with `transferredBySpouse` true is income from such an asset: it is taxed with the other adult
of a two-adult household (the transferor), for the 2026 key and later. Without the flag nothing changes.
-/

namespace InGlobal.Clubbing
open TaxKernel TaxKernel.Global Lean

def rewrite (g : CanonGlobal) : CanonGlobal :=
  let raws := (TaxKernel.K.«incomes».arr g.raw).toList
  let flagged (k : Nat) : Bool := (raws.getD k Json.null).getObjValD TaxKernel.K.«transferredBySpouse».name == Json.bool true
  if g.household.adults.length != 2 || !((List.range raws.length).any flagged) then g else
  let other (p : Nat) : Nat := if p == 0 then 1 else 0
  let incomes := g.incomes.zipIdx.map fun (x, k) => if flagged k then { x with person := other x.person } else x
  let raws2 := raws.zipIdx.map fun (r, k) =>
    if flagged k then r.setObjVal! TaxKernel.K.«person».name (toJson (other ((r.getObjValAs? Nat "person").toOption.getD 0))) else r
  { g with incomes := incomes, raw := g.raw.setObjVal! TaxKernel.K.«incomes».name (Json.arr raws2.toArray) }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with route := fun g => m.route (rewrite g),
           families := m.families.map fun f => { f with run := fun args g prev => f.run args (rewrite g) prev } }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years.map fun m => if (m.year.toNat?.getD 2026) ≥ 2026 then wrap m else m }

end InGlobal.Clubbing
