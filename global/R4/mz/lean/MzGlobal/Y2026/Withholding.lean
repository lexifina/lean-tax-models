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
def out26 (c : Canon) : Out :=
  let old := MzTax.out c
  let it := sumInts ((c.adults.zip (List.range c.adults.length)).map fun (a, i) => 12 * monthly26 (divR .down a.wages 12) (if i == 0 then c.nChildren else 0))
  { old with
    incomeTax := it,
    detail := [Out.d "taxBeforeCredits" it, Out.dStr "note" "Lei 11/2025 art. 1, CIRPS art. 65-A monthly withholding table; 12 equal months; final annual assessment carried forward, 2026 unverified"],
    unsupported := (old.unsupported.filter fun t => !t.startsWith "no amendment of the CIRPS after Lei 20/2013") ++ ["2026 monthly table read in BR 248 suplemento, 29.12.2025 p.17; CIRPS annual assessment provisions and current art.54 base text unread: carried forward, 2026 unverified; monthly withholding is not a verified final annual assessment"] }
-- Published top-row amounts, including the corrected three-dependant column.
#guard monthly26 144750 0 == 28375
#guard monthly26 144750 1 == 28325
#guard monthly26 144750 2 == 28300
#guard monthly26 144750 3 == 28275
#guard monthly26 144750 4 == 28225
#guard MzTax.monthly 144750 3 == 27275
#guard monthly26 200000 3 == 45955
#guard monthly26 200000 0 == MzTax.monthly 200000 0
end MzGlobal.Y2026.Withholding
