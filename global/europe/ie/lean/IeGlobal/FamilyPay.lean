import IeGlobal.HouseholdConcepts

/-!
# Pay to a spouse from the family business above the value of the work

Taxes Consolidation Act 1997 s. 81 (2) (a) (irishstatutebook.ie; Revenue Notes for Guidance, Finance Act 2025
edition): in computing trading profits "no sum shall be deducted in respect of ... any disbursement or expenses, not
being money wholly and exclusively laid out or expended for the purposes of the trade or profession". Pay to the
owner's spouse above the commercial value of the work is not deductible and stays in the owner's profit
(simplification: the excess is taxed as the owner's earned income and not also as the spouse's).

Adult keys: `wagePaidByFamilyBusiness` (true: the adult's wages are paid by the business or company of the other
adult) and `genuineWorkValue` (the market pay for the work the adult actually does). The part of the adult's wages
above `genuineWorkValue` is taken off that adult and added to the wages of the other adult, for the 2026 key and
later. Without both keys nothing changes.
-/

namespace IeGlobal.FamilyPay
open TaxKernel TaxKernel.Global Lean IeGlobal.HouseholdConcepts

def rewrite (g : CanonGlobal) : CanonGlobal :=
  let n := (arr (hhJ g) "adults").length
  if n != 2 then g else
  (List.range n).foldl (fun (g : CanonGlobal) (i : Nat) =>
    let h := hhJ g
    let a := (arr h "adults").getD i Json.null
    if !(flag a "wagePaidByFamilyBusiness") || !(has a "genuineWorkValue") then g else
    let excess := max (num a "wages" - max (num a "genuineWorkValue") 0) 0
    if excess == 0 then g else
    let j : Nat := if i == 0 then 1 else 0
    withHh g (mapIdx (mapIdx h "adults" i (fun x => addI x "wages" (0 - excess))) "adults" j (fun x => addI x "wages" excess))) g

def wrap (m : GlobalModel) : GlobalModel :=
  { m with route := fun g => m.route (rewrite g),
           families := m.families.map fun f => { f with run := fun args g prev => f.run args (rewrite g) prev } }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years.map fun m => if (m.year.toNat?.getD 2026) ≥ 2026 then wrap m else m }

end IeGlobal.FamilyPay
