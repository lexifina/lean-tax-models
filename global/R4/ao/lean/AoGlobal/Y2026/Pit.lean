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
def out (c : Canon) : Out :=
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
end AoGlobal.Y2026.Pit
