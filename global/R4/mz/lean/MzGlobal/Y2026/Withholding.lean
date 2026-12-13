import MzTax.Basic
namespace MzGlobal.Y2026.Withholding
open TaxKernel
def table26 : List MzTax.Row :=
  MzTax.table.map fun r => if r.lo == 14475000 then { r with vals := [some 2837500, some 2832500, some 2830000, some 2827500, some 2822500] } else r
def monthly26 (meticais : Int) (dependants : Nat) : Int :=
  match (table26.filter fun r => r.lo ≤ 100 * meticais).getLast? with
  | none => 0
  | some r =>
    match r.vals.getD (min dependants 4) none with
    | none => 0
    | some v => divR .halfUp (v + divR .down (r.coef * (100 * meticais - r.lo)) BP) 100

/-- Tax reduction obtained if adult `a` claims all `d` household dependants in 2026.
    CIRPS (Lei n.º 33/2007, as amended by Lei n.º 20/2013) art. 18 n.ºs 2, 3 a) and 6:
    each spouse is taxed individually and spouses agree which spouse declares the
    dependants, provided no dependant appears on more than one return (Autoridade
    Tributária CIRPS Guide, Q. 45 and Q. 55). Art. 65-A (Lei n.º 11/2025 art. 1)
    governs monthly wage withholding; art. 60 n.º 1 b) grants the annual dependant
    credit on non-wage income when the adult has no wages. -/
def depSaving26 (a : Adult) (i : Nat) (rent : Int) (d : Nat) : Int :=
  if d == 0 then 0
  else if a.wages > 0 then
    let m := divR .down a.wages 12
    12 * (monthly26 m 0 - monthly26 m d)
  else
    let base := pos a.selfEmployment + (if i == 0 then rent else 0)
    MzTax.annualTax base 0 - MzTax.annualTax base d

/-- Index of the single adult claiming household dependants when no explicit choice is
    supplied in the input (CIRPS art. 18 n.º 6; AT CIRPS Guide Q. 45, Q. 55).
    Chooses the adult with the largest dependant tax reduction, breaking ties by
    higher wages, then higher self-employment income, then lowest adult index. -/
def depClaimantIdx (c : HouseholdLine) : Nat :=
  let r := c.rentalIncome
  let rent := if r ≤ 0 then r else if c.year ≥ 2026 then r else r - r * 30 / 100
  let indexed := c.adults.zip (List.range c.adults.length)
  let better (a b : Adult × Nat) : Bool :=
    let sa := depSaving26 a.1 a.2 rent c.nChildren
    let sb := depSaving26 b.1 b.2 rent c.nChildren
    if sa ≠ sb then sa > sb
    else if a.1.wages ≠ b.1.wages then a.1.wages > b.1.wages
    else if a.1.selfEmployment ≠ b.1.selfEmployment then a.1.selfEmployment > b.1.selfEmployment
    else a.2 < b.2
  match indexed with
  | [] => 0
  | x :: xs => (xs.foldl (fun best cur => if better cur best then cur else best) x).2

/-- 2026 non-wage IRPS assessment matching `MzTax.otherTax`, crediting dependants only
    to `depIdx` (when that adult has no wages) so no dependant is claimed more than once
    across spouses or income categories (CIRPS art. 18 n.º 6). -/
def otherTax26 (c : HouseholdLine) (depIdx : Nat) : Int :=
  let r := c.rentalIncome
  let rent := if r ≤ 0 then r else if c.year ≥ 2026 then r else r - r * 30 / 100
  let annual := sumInts ((c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    MzTax.annualTax (pos a.selfEmployment + (if i == 0 then rent else 0))
      (if i == depIdx && a.wages ≤ 0 then c.nChildren else 0))
  annual + pos c.interest * 10 / 100 +
    pos c.dividends * (if (c.bool? "dividendsListed").getD false then 10 else 20) / 100

def out26 (c : HouseholdLine) : Out :=
  let old := MzTax.out c
  let depIdx := depClaimantIdx c
  let it := sumInts ((c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    12 * monthly26 (divR .down a.wages 12) (if i == depIdx then c.nChildren else 0)) + otherTax26 c depIdx
  { old with
    incomeTax := it,
    detail := [Out.d "taxBeforeCredits" it, Out.dStr "note" "Lei 11/2025 art. 1, CIRPS art. 65-A monthly withholding table; 12 equal months; final annual assessment unverified"],
    unsupported := old.unsupported ++ ["Lei 11/2025 art. 1 does not reproduce CIRPS art. 65-A n.º 6 from the 2017 republication; 2026 monthly withholding is not a verified final annual assessment"] }

-- Published top-row amounts, including the corrected three-dependant column.
-- provenance: official-example (cited, unverified)
#guard monthly26 144750 0 == 28375
#guard monthly26 144750 1 == 28325
#guard monthly26 144750 2 == 28300
#guard monthly26 144750 3 == 28275
#guard monthly26 144750 4 == 28225
#guard MzTax.monthly 144750 3 == 27275
#guard monthly26 200000 3 == 45955
#guard monthly26 200000 0 == MzTax.monthly 200000 0

-- Dependant allocation symmetry across adult orderings (CIRPS art. 18 n.º 6).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out26 { id := "qa", year := 2026, married := true, children := [{ age := 10 }], adults := [{ age := 45, wages := 400000 }, { age := 45, wages := 0 }] }).incomeTax == 22104
#guard (out26 { id := "qa", year := 2026, married := true, children := [{ age := 10 }], adults := [{ age := 45, wages := 0 }, { age := 45, wages := 400000 }] }).incomeTax == 22104
#guard (out26 { id := "qa", year := 2026, married := true, children := [{ age := 10 }, { age := 8 }], adults := [{ age := 45, wages := 400000 }, { age := 45, wages := 200000 }] }).incomeTax == (out26 { id := "qa", year := 2026, married := true, children := [{ age := 10 }, { age := 8 }], adults := [{ age := 45, wages := 200000 }, { age := 45, wages := 400000 }] }).incomeTax
#guard (out26 { id := "qa", year := 2026, married := true, children := [{ age := 10 }], adults := [{ age := 45, selfEmployment := 400000 }, { age := 45 }] }).incomeTax == (out26 { id := "qa", year := 2026, married := true, children := [{ age := 10 }], adults := [{ age := 45 }, { age := 45, selfEmployment := 400000 }] }).incomeTax
#guard (out26 { id := "qa", year := 2026, married := true, children := [{ age := 10 }], adults := [{ age := 45, selfEmployment := 400000 }, { age := 45, wages := 400000 }] }).incomeTax == (out26 { id := "qa", year := 2026, married := true, children := [{ age := 10 }], adults := [{ age := 45, wages := 400000 }, { age := 45, selfEmployment := 400000 }] }).incomeTax
end MzGlobal.Y2026.Withholding
