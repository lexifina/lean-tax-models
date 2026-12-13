import BaGlobal.Pit
import TaxKernel.WellFormed

/-!
# BA 2025: Porez na dodanu vrijednost (5111); excises not modelled in this pass

Source: PwC Worldwide Tax Summaries, Bosnia and Herzegovina, Corporate - Other taxes, accessed 2025-07-31 (an archived copy; `ba/law/pwc_other_wb2025.html`); sha256 in `law/SHA256SUMS`.
* VAT 17 %, one rate in the whole country; no reduced rate
* registration: taxable supplies > BAM 100 000 (PwC page reviewed 6 February 2025)
-/

namespace BaGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Porez na dodanu vrijednost", standard := 1700, threshold := 100000,
    classOf := fun gd => match gd with
      | .health | .education | .financial | .insurance | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Zakon o porezu na dodanu vrijednost BiH (17 %, no reduced rate; registration above BAM 100 000)"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Porez na dodanu vrijednost", covers := [.vat],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else []) }]

def absent : List Absent :=
  []

def notes : List String := ["BA 5111: PwC, last reviewed 6 February 2025"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies taken from the EU-style structure the source describes (health, education, finance, insurance, residential rent), not quoted item by item"] else [])
  ++ (if !g.consumption.isEmpty then ["the act's own text not reached: rates from PwC Worldwide Tax Summaries (reliable secondary host)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 11700 } == 1700
#guard vat.net { turnover := 100000, sales := [{ good := .other, net := 100000 }] } == 0

end BaGlobal.Consumption

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/uino_vat_law_09_05.txt: "VIII . PORESKA STOPA Član 23. Standardna stopa Standardna stopa PDV-a na oporezivi promet dobara i usluga i uvoz dobara u Bosnu i Hercegovinu iznosi 17%. IX. OSLOBAĐANJA OD PLAĆANJA PDV-A Č", quoted): standard rate 17 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 170,000, and a tax-inclusive price of 1,170,000 holds 170,000
#guard BaGlobal.Consumption.vat.outputTax [{ good := .other, net := 1000000 }] == 170000
#guard BaGlobal.Consumption.vat.embedded { good := .other, amount := 1170000 } == 170000
-- B3 statute tests: end
