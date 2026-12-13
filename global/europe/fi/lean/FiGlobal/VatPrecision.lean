import FiGlobal.Y2026.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! 
National Finland, 2025 and2026. AVL1501/1993 sections84,85,85a: existing
country Vat definitions choose the dated rates and goods classes.
84: "Suoritettava vero on 25,5 prosenttia veron perusteesta" (462/2024,
effective1.9.2024). 2025 section85 uses the existing14% definition;
2026 section85intro (1358/2025,22.12.2025,effective1.1.2026) says
"suoritettava vero on 13,5 prosenttia veron perusteesta".
Official https://www.finlex.fi/fi/lainsaadanto/1993/1501,
held alvl_new.html SHA2566f936617d10e451dbdab8a9e5724d3b067d7126d9d76cd60a7751db89bcf2e08.
Vero VAT-calculation guidance, updated1.1.2026,fetched27.11.2026:
"Ilmoita veron määrä sentin tarkkuudella." Official
https://www.vero.fi/yritykset-ja-yhteisot/verot-ja-maksut/arvonlisaverotus/arvonlis%C3%A4verolaskuri/,
held VAT_vero_finnish.html SHA2561f507068f96984eb05ab8d95cf6a7d161b46f70094a399ea3b78ebbd5b847c9e.
Tax-inclusive basket prices are retained in cents. Each item's VAT is
rounded to cents, then summed; half-up is the existing monetary rounding
convention, not a separate claim about a statutory tie rule. No whole-EUR
intermediate conversion. The ordinary Charge amount is retained; the
cent amount is available as pit.detail.vatBasketCents for precise readers.
No business output/input VAT, registration threshold or classification
is changed. Existing class qualifications remain those of Consumption.
-/
namespace FiGlobal.VatPrecision
open TaxKernel TaxKernel.Global Lean

def basketCents (g : CanonGlobal) : Option Int :=
  if (g.year != 2025 && g.year != 2026) || g.consumption.isEmpty then none else
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  if js.length != g.consumption.length then none else
  let v := if g.year == 2026 then FiGlobal.Y2026.Consumption.vat26 else FiGlobal.Consumption.vat
  some (isum ((g.consumption.zip js).map fun (s, j) =>
    let cents := pos (FiTax.centsField j "amount" (100 * s.amount))
    let r := v.rateOf s.good
    divR .halfUp (cents * r) (BP + r)))

def mark (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let c := m.route g
  match basketCents g with
  | none =>
    match c.raw with
    | .obj _ => { c with raw := c.raw.setObjVal! TaxKernel.K.«_fiVatBasketCents».name Json.null }
    | _ => c
  | some cents =>
    let raw := match c.raw with
      | .obj xs => Json.obj xs
      | _ => Json.mkObj []
    { c with raw := raw.setObjVal! TaxKernel.K.«_fiVatBasketCents».name (toJson cents) }

def attach (c : HouseholdLine) (j : Json) : Json :=
  match c.raw.getObjValAs? Int "_fiVatBasketCents" with
  | .error _ => j
  | .ok cents =>
    match j with
    | .obj _ =>
      let d := match j.getObjValD TaxKernel.K.«detail».name with
        | .obj xs => Json.obj xs
        | _ => Json.mkObj []
      j.setObjVal! TaxKernel.K.«detail».name (d.setObjVal! TaxKernel.K.«vatBasketCents».name (toJson cents))
    | _ => j

def wrap (m : GlobalModel) : GlobalModel :=
  { m with route := mark m, pit := fun args c => attach c (m.pit args c) }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }
end FiGlobal.VatPrecision
