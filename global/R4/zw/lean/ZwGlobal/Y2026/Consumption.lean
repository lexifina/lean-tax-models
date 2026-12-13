import ZwGlobal.Consumption
import TaxKernel.WellFormed

/-! # Zimbabwe 2026: VAT (5111)

Finance Act, 2025 (No. 7 of 2025; Government Printer edition distributed by Veritas, copy held at
`world/B09-southern-africa/zw/law/node7806.pdf`, the copy the 2025 build cites; read by research F) s. 34: "With
effect from the 1st January, 2026, the Schedule to Chapter IV of the Finance Act [Chapter 23:04] is amended in Part I
('General Rate of Value Added Tax') by the deletion of 'fifteen per centum' and the substitution of 'fifteen comma five
per centum'" (A). ZIMRA Public Notice 07 of 2026 (Internet Archive 20260129) confirms 15 % for December 2025 and 15,5 %
from January 2026. One period in 2026. s. 44 (VAT Act s. 13A, withholding on digital services from 1.1.2026) not
modelled; zero-rated and exempt supplies not applied, as in 2025. Builder 3. -/

namespace ZwGlobal.Y2026
open TaxKernel TaxKernel.Global

def vatX26 : Vat := { ZwGlobal.vatX with standard := 1550 }

-- provenance: property (well-formedness of the parameter record)
theorem vatX26_valid : TaxKernel.Global.Vat.wf vatX26 = true := by decide

def vat26 : Family := R4.vatFamily vatX26
  "Finance Act [Chapter 23:04] Chapter IV Schedule Part I ('fifteen comma five per centum') as amended by Finance Act 2025 (No. 7 of 2025) s. 34, from 1 Jan 2026 (A)"

def consumptionFamilies26 : List Family := [vat26]

def consumptionNotes26 (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["VAT 15,5 % from 1 Jan 2026 (Finance Act 2025 s. 34); zero-rated basic foods not separable; withholding on digital services (VAT Act s. 13A, Finance Act 2025 s. 44) not modelled",
   "excises not modelled (not researched for 2026)"]

/- 115.50 including 15,5 % carries 15.50; the 2025 rule: 115 including 15 % carries 15. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX26.embedded { good := .other, amount := 11550 } == 1550
#guard ZwGlobal.vatX.embedded { good := .other, amount := 11500 } == 1500
/- Year boundary on the same price: 11 550 carries 1 550 in 2026 but 1 506 under the 2025 rate (11 550 x 15 / 115 = 1 506.5, rounded as the kernel part does). -/
#guard ZwGlobal.vatX.embedded { good := .other, amount := 11550 } != 1550
#guard vat26.name == ZwGlobal.vat.name

end ZwGlobal.Y2026

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/zw_zimra_pn_4441.pdf.txt: "in year 2025 (VAT rate 15%) b) Work backwards to obtain the Value of Supply that result in the same Total Output Tax in point (a) if the VAT rate was 15.5%. c) Add the Value of Supply (VAT r", quoted): standard rate 15.5 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 155,000, and a tax-inclusive price of 1,155,000 holds 155,000
#guard ZwGlobal.Y2026.vatX26.outputTax [{ good := .other, net := 1000000 }] == 155000
#guard ZwGlobal.Y2026.vatX26.embedded { good := .other, amount := 1155000 } == 155000
-- B3 statute tests: end
