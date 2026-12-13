import AoGlobal.Model
import AoTax.Basic
import TaxKernel.Global2

/-! # Angola: employment income table for 2026
Lei 14/25 art.21(3), Annex I (DR I Serie 244, 30 December 2025, p.23180), art.43.
The Annex table is read on the held gazette page image. Existing non-employment rules are carried forward, 2026 unverified.
-/
namespace AoGlobal.Y2026.Pit
open TaxKernel
def table : List AoTax.Row :=
  [⟨0, 0, 0, 0⟩, ⟨150001, 12500, 1600, 150000⟩, ⟨200001, 31250, 1800, 200000⟩,
   ⟨300001, 49250, 1900, 300000⟩, ⟨500001, 87250, 2000, 500000⟩,
   ⟨1000001, 187250, 2100, 1000000⟩, ⟨1500001, 292250, 2200, 1500000⟩,
   ⟨2000001, 402250, 2300, 2000000⟩, ⟨2500001, 517250, 2400, 2500000⟩,
   ⟨5000001, 1117250, 2450, 5000000⟩, ⟨10000001, 2342250, 2500, 10000000⟩]
def monthTax (x : Int) : Int :=
  let r := (table.filter (fun r => r.lo ≤ x)).getLast?.getD ⟨0, 0, 0, 0⟩
  r.fixed + pos (x - r.base) * r.rate / BP
def monthIRT (m : Int) : Int := monthTax (pos (m - AoTax.inss m))
def yearIRT (w : Int) : Int := perPeriod 12 monthIRT w
def out (c : HouseholdLine) : Out :=
  let old := AoTax.out c
  let was := sumInts (c.adults.map fun a => AoTax.yearIRT a.wages)
  let now := sumInts (c.adults.map fun a => yearIRT a.wages)
  { old with
    incomeTax := old.incomeTax - was + now
    detail := old.detail.map fun (k,v) =>
      if k == "irtGrupoA" then Out.d k now
      else if k == "note" then Out.dStr k "Lei 14/25 art.21(3), Annex I (DR 244 p.23180), effective 1 January 2026; monthly employment table. INSS and Group B carried forward, 2026 unverified."
      else (k,v) }
-- Annex I's published row figures and its exempt boundary (independent of the 2025 implementation).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard monthTax 150000 == 0
#guard monthTax 150001 == 12500
#guard monthTax 200000 == 20500
#guard monthTax 200001 == 31250
#guard monthTax 500000 == 87250
#guard monthTax 1000000 == 187250
#guard monthTax 10000000 == 2342250
-- provenance: statute (Lei 14/25 art. 21 n.º 3, Anexo I, DR I Série 244, 30 Dec 2025: 'parcela fixa' + 'taxa' x 'excesso de'; worked by hand: e.g. 176 543: 12 500 + 16 % x 26 542 = 16 746 (floor); 1 234 567: 187 250 + 21 % x 234 566 = 236 509; 12 345 678: 2 342 250 + 25 % x 2 345 677 = 2 928 669)
#guard monthTax 123456 == 0
#guard monthTax 176543 == 16746
#guard monthTax 234567 == 37472
#guard monthTax 412345 == 70595
#guard monthTax 765432 == 140336
#guard monthTax 1234567 == 236509
#guard monthTax 1765432 == 350645
#guard monthTax 2345678 == 481755
#guard monthTax 3456789 == 746879
#guard monthTax 7654321 == 1767558
#guard monthTax 12345678 == 2928669
-- provenance: statute (Lei 14/25 Anexo I with DP 227/18 art. 12 n.º 1 worker 3 %: monthly 1 234 568 - 37 037 = 1 197 531; 187 250 + 21 % x 197 530 = 228 731; x 12 = 2 744 772)
#guard yearIRT 14814816 == 2744772
end AoGlobal.Y2026.Pit
