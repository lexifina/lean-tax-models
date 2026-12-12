import CoGlobal.HouseholdConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Discount accrued on a bond: interest, not a capital gain

Estatuto Tributario art. 395 (dian.gov.co text): financial yields are "intereses, descuentos, beneficios, ganancias,
utilidades y, en general, lo correspondiente a rendimientos de capital o a diferencias entre valor presente y valor
futuro"; art. 397: "En el caso de títulos con descuento, tanto el rendimiento como la retención se causan en el
momento de la enajenación del respectivo título, sobre la diferencia entre el valor nominal del título y el de
colocación". The discount of a bond is a financial yield of the capital-income schedule when the bond is sold, not an
occasional gain (art. 300).

Record key `disposals[].accruedDiscount`: the part of the proceeds of a bond that is discount or redemption premium
earned over the holding period. It is taken out of the gain of the record (added to its cost) and added to the
household's `interest`, for the 2026 key and later. Without the key nothing changes.
-/

namespace CoGlobal.BondDiscount
open TaxKernel TaxKernel.Global Lean CoGlobal.HouseholdConcepts

def rewrite (g : CanonGlobal) : CanonGlobal :=
  let raws := (TaxKernel.K.«disposals».arr g.raw).toList
  let disc (k : Nat) : Int := max (TaxKernel.K.«accruedDiscount».int (raws.getD k Json.null)) 0
  let total := isum ((List.range raws.length).map disc)
  if total == 0 then g else
  let ds := g.disposals.zipIdx.map fun (x, k) => { x with cost := x.cost + disc k }
  let raws2 := raws.zipIdx.map fun (r, k) => if disc k == 0 then r else r.setObjVal! TaxKernel.K.«cost».name (toJson (TaxKernel.K.«cost».int r + disc k))
  let g1 : CanonGlobal := { g with disposals := ds, raw := g.raw.setObjVal! TaxKernel.K.«disposals».name (Json.arr raws2.toArray) }
  withHh g1 (TaxKernel.K.«interest».addInt (hhJ g1) total)

def wrap (m : GlobalModel) : GlobalModel :=
  { m with route := fun g => m.route (rewrite g),
           families := m.families.map fun f => { f with run := fun args g prev => f.run args (rewrite g) prev } }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years.map fun m => if (m.year.toNat?.getD 2026) ≥ 2026 then wrap m else m }

end CoGlobal.BondDiscount
