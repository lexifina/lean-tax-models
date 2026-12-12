import IrGlobal.Pit
import TaxKernel.WellFormed

/-!
# Iran 2025: consumption taxes (P1, first pass)

First pass (R3, 2026-11-21): Value added tax (10 % in 1404) (grade C); Taxes on cigarettes, fuel and soft drinks under the VAT Law (grade C). Statutes, what was tried and what would unlock each are in results/taxes/Consumption.json.
-/

namespace IrGlobal.Consumption
open TaxKernel TaxKernel.Global

/-- Budget Law 1404 (Part One), Note 1(خ), in force in Iranian year 1404:
"در سال ۱۴۰۴ نرخ مالیات بر ارزش افزوده موضوع ماده (۷) ... به میزان یک واحد درصد ... افزایش می‌یابد تا کل نرخ مالیات بر ارزش افزوده، برابر (۱۰) درصد گردد".
Official promulgated scan (13 Bahman 1403), p. 8, https://www.ekhtebar.ir/wp-content/uploads/2025/02/قانون-بودجه-۱۴۰۴.pdf, SHA-256 561363b20facbb499dcf718ae2af8c0994111db757e26cd5bd3f9b827125552f.
Only standard-rated clothing baskets are computed; other goods, exemptions, and company input credits are not modelled. -/
def vat1404 : Vat :=
  { name := "VAT", standard := 1000,
    classOf := fun good => if good == .clothing then .standard else .exempt }

-- provenance: property (well-formedness of the parameter record)
theorem vat1404_valid : TaxKernel.Global.Vat.wf vat1404 = true := by decide

def fam0 : Family :=
  { name := "5111 VAT", covers := [.vat],
    run := fun _ g _ =>
      if g.entity == .household && g.consumption.isEmpty == false &&
          g.consumption.all (fun s => s.good == .clothing) then
        [vat1404.basketCharge g.consumption "Budget Law 1404 Part One Note 1(خ), 10% on Article 7 standard-rated supplies"]
      else [] }

def families : List Family := [fam0]

def absent : List Absent := []

def notes : List String := ["IR 1404: 10% standard VAT on clothing baskets; other goods and company supplies not modelled"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty && g.company.sales.isEmpty then []
  else if g.entity == .household && g.consumption.all (fun s => s.good == .clothing) && g.company.sales.isEmpty then []
  else ["IR VAT outside the 1404 standard clothing basket not modelled"]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 0

end IrGlobal.Consumption
