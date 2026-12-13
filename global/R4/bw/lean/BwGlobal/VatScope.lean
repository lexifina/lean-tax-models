import BwGlobal.MF
import TaxKernel.Global2.MultiYear

/-!
# Botswana: uncertain 2026 VAT food classification

Value Added Tax Act 15/2026 s. 7(2): zero for zero-rated supplies and
"any other taxable supply ... a rate of 14 per cent". Schedule 1 Part III
paragraph 1(b) lists specified foodstuffs "in their natural state and not mixed
with other products"; paragraph 1(c)(i) separately specifies brown bread under
Customs Tariff Heading 1905.90.40. Gazette 1 July 2026, official BURS:
https://www.burs.org.bw/index.php/tax/tax-laws-2026?download=958:value-added-tax-act-2026
SHA256 50f058cb502ffc02937ef13d14c723715b19e78c487c3627e8b66c6597cf81b1.
BURS notice dated 9 July 2026 says the Act "commenced on the 1st July 2026":
https://www.burs.org.bw/images/Zero-Rated%20FoodStuff-%20Under%20Vat%20Act%20of%202026.pdf
SHA256 c481ce1b70aa5eeb06782a6727362153a0f3eb19fe6523ce900b43b4d37b9922.
The commencement Order specified by s. 1 remains unread.

This layer does not decide the date, the 2025 law or the January-June 2026 law.
Generic food inputs lack the classification needed after July; prior-period food
law is unread. Suppress the unclassified charge with an unsupported note rather
than assign any rate. The pre-existing standard-category family is retained;
its applicability before July is not validated by this layer. Company VAT is
unsupported when unclassified food input or sales affect apportionment.
Registration, domestic supply and timing remain existing model assumptions.
National Botswana; no sub-national rule.
-/

namespace BwGlobal.VatScope
open TaxKernel TaxKernel.Global

def ambiguousBasket (g : CanonGlobal) : Bool :=
  g.consumption.any fun s => s.good == .food && s.amount != 0

def ambiguousCompany (g : CanonGlobal) : Bool :=
  g.entity == .company &&
    (g.company.sales.any (fun s => s.good == .food && s.net != 0) ||
     g.company.inputs.any (fun s => s.good == .food && s.net != 0))

def scopedFamily (f : Family) : Family :=
  { f with run := fun args g prev =>
      let co := g.company
      let co1 := if ambiguousCompany g then { co with sales := [] } else co
      let g1 := { g with consumption := g.consumption.filter (fun s => s.good != .food || s.amount == 0), company := co1 }
      f.run args g1 prev }

def scopedModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map fun f =>
      if f.isFamily BwGlobal.vat then scopedFamily f else f,
    unsupported := fun args g => m.unsupported args g ++
      (if ambiguousBasket g then ["VAT on generic food is unsupported: product, preparation and applicable period need verification"] else []) ++
      (if ambiguousCompany g then ["Company VAT is unsupported when food inputs or sales lack product, preparation or applicable-period facts"] else []) }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years.map fun m => if (toString m.year) == "2026" then scopedModel m else m }

end BwGlobal.VatScope
