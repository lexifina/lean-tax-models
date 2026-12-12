import SiGlobal.HouseholdConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Pay to a spouse from the family business above the value of the work

ZDDPO-2 čl. 29 as set out in the Financial Administration's 2026 guide to the corporate income tax (FURS, Davek od
dohodkov pravnih oseb; the article itself was not reached on pisrs.si): not recognised are «odhodke, ki niso neposreden
pogoj za opravljanje dejavnosti in niso posledica opravljanja dejavnosti, imajo značaj privatnosti ali niso skladni z
običajno poslovno prakso». Pay to the owner's spouse above the value of the work is such an expense: it is not
deductible and is taxed with the owner (simplification: as the owner's earned income).

Adult keys: `wagePaidByFamilyBusiness` (true: the adult's wages are paid by the business or company of the other
adult) and `genuineWorkValue` (the market pay for the work the adult actually does). The part of the adult's wages
above `genuineWorkValue` is taken off that adult and added to the wages of the other adult, for the 2026 key and
later. Without both keys nothing changes.
-/

namespace SiGlobal.FamilyPay
open TaxKernel TaxKernel.Global Lean SiGlobal.HouseholdConcepts

def rewrite (g : CanonGlobal) : CanonGlobal :=
  let n := ((TaxKernel.K.«adults».arr (hhJ g)).toList).length
  if n != 2 then g else
  (List.range n).foldl (fun (g : CanonGlobal) (i : Nat) =>
    let h := hhJ g
    let a := ((TaxKernel.K.«adults».arr h).toList).getD i Json.null
    if !(TaxKernel.K.«wagePaidByFamilyBusiness».bool a) || !(TaxKernel.K.«genuineWorkValue».has a) then g else
    let excess := max (TaxKernel.K.«wages».int a - max (TaxKernel.K.«genuineWorkValue».int a) 0) 0
    if excess == 0 then g else
    let j : Nat := if i == 0 then 1 else 0
    withHh g (mapIdx (mapIdx h "adults" i (fun x => TaxKernel.K.«wages».addInt x (0 - excess))) "adults" j (fun x => TaxKernel.K.«wages».addInt x excess))) g

def wrap (m : GlobalModel) : GlobalModel :=
  { m with route := fun g => m.route (rewrite g),
           families := m.families.map fun f => { f with run := fun args g prev => f.run args (rewrite g) prev } }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years.map fun m => if (m.year.toNat?.getD 2026) ≥ 2026 then wrap m else m }

end SiGlobal.FamilyPay
