import TaxKernel.Global
import TaxKernel.Global2.MultiYear

/-! # Declared statutory acquisition value

WBR art.9(1), both 2025 and 2026: "De belasting wordt berekend over de
waarde ... De waarde is ten minste gelijk aan die van de tegenprestatie."
https://wetten.overheid.nl/BWBR0002740/2025-07-01
https://wetten.overheid.nl/BWBR0002740/2026-01-01
The existing assessed input is the statutory value, after any applicable
special valuation rules; it is not necessarily the municipal WOZ value.
For a supplied value above consideration, use that value in the transfer
duty family, including its existing art.15(1)(p) whole-home value ceiling:
2025 "niet uitkomt boven € 525.000"; 2026 "niet uitkomt boven € 555.000".
Existing acquisition classifications and relief conditions remain unchanged.
-/
namespace NlGlobal.PurchaseValue
open TaxKernel TaxKernel.Global Lean

def increases (p : Purchase) : Bool :=
  [.home, .realEstate, .land].contains p.kind && decide (0 ≤ p.assessed && p.price < p.assessed)
def adjust (p : Purchase) : Purchase :=
  if increases p then { p with price := p.assessed } else p
def rawPurchases : List Purchase → List Json → List Json
  | p :: ps, j :: js =>
      (if increases p then j.setObjVal! "price" (toJson p.assessed) else j) :: rawPurchases ps js
  | _, js => js
def adjusted (g : CanonGlobal) : CanonGlobal :=
  { g with purchases := g.purchases.map adjust,
           raw := g.raw.setObjVal! "purchases"
             (Json.arr (rawPurchases g.purchases (arrField g.raw "purchases").toList).toArray) }
def wrapFamily (f : Family) : Family :=
  { f with run := fun args g previous =>
      if (g.year == 2025 || g.year == 2026) && f.name == "4400 transfer duties" &&
          g.purchases.any increases then
        let events := (g.purchases.zipIdx.filter fun (p, _) => increases p).map
          fun (_, i) => s!"purchase {i + 1}"
        (f.run args (adjusted g) previous).map fun c =>
          if c.oecd == .transactions && events.contains c.event then
            { c with statute := c.statute ++ "; WBR art.9(1): declared statutory value, at least consideration" }
          else c
      else f.run args g previous }
def wrap (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrapFamily }
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end NlGlobal.PurchaseValue
