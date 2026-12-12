import NoGlobal.HouseholdConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Pay to a spouse from the family business above the value of the work

Skatteloven § 2-11 (2) (Lovdata, current text): "Ved inntekt av bedrift som tilhører den ene eller begge ektefeller, kan
ektefellene etter nærmere dokumentasjon skattlegges for en forholdsmessig andel av overskuddet som svarer til
arbeidsinnsats og deltakelse i virksomheten." A spouse is taxed on the business income only as far as it answers to
that spouse's work; pay beyond it stays with the spouse whose business it is (§ 13-2 on circumvention reaches the
same result for pay routed through a company).

Adult keys: `wagePaidByFamilyBusiness` (true: the adult's wages are paid by the business or company of the other
adult) and `genuineWorkValue` (the market pay for the work the adult actually does). The part of the adult's wages
above `genuineWorkValue` is taken off that adult and added to the wages of the other adult, for the 2026 key and
later. Without both keys nothing changes.
-/

namespace NoGlobal.FamilyPay
open TaxKernel TaxKernel.Global Lean NoGlobal.HouseholdConcepts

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

end NoGlobal.FamilyPay
