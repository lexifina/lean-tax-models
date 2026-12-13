import NzGlobal.Pit
import NzGlobal.ChargeIds
import TaxKernel.Global2

/-!
# New Zealand 2025-26: bright-line test for residential land stacked on the 1.x income tax (1100, kernel 2.5.0)

Income Tax Act 2007, Part C subpart CB, version as at 1 July 2026 (legislation.govt.nz `act/public/2007/97/en/latest/
parts/DLM1512389/`, an archived copy 20260714104121; `nz/law/wb/ita2007_partCB_wb20260714.html`; the live site answers 202
to scripts). The 2-year test applies to disposals from 1 July 2024 (Taxation (Annual Rates for 2023-24, Multinational
Tax, and Remedial Matters) Act 2024), so the same text governs 2025:
* **s. CB 6A (1)**: an amount derived from disposing of residential land is income if the bright-line end date is
  within 2 years of the bright-line start date ((2): normally the date the transfer to the person was registered).
* **s. CB 16A (1)**: not if the land was used predominantly, for most of the bright-line period, for the person's main
  home ((3): not more than twice in 2 years, no regular pattern).
* Cost of the land is deductible (s. DB 23, not read here): the income is the gain (proceeds less cost and costs).
The gain enters taxable income through the 1.x household field `rentalIncome` (NzTax: taxed in full at the s. RA/Sch. 1
scale; no ACC earners' levy, which `selfEmployment` would attract). The 1.x model splits household fields equally
between adults: for a couple the gain is shared, not taxed on the owner alone (flagged).
Not modelled: ring-fenced bright-line losses (s. EL 20), rollover relief, `realEstate` other than residential land
(taken as residential), the main-home limits of s. CB 16A (3).
-/

namespace NzGlobal.Stack
open TaxKernel TaxKernel.Global

def brightLine : StackRule :=
  { name := "Bright-line test: residential land sold within 2 years (income)",
    statute := "Income Tax Act 2007 s. CB 6A (1), (2); s. CB 16A (1) (main home); rates: Sch. 1 Part A (1.x model)",
    gainKinds := [.home, .realEstate, .land],
    gainRule := { exemptAfterMonths := 24, mainHomeExempt := true },
    chargeId := some NzGlobal.ChargeIds.BrightLine,
    into := .rentalIncome }

/-- Gain on the sale or maturity of a debt instrument (3 Dec 2026). Income Tax Act 2007 s. CC 3 (1): «If a person
who is a party to a financial arrangement is treated as deriving an amount of income under the financial
arrangement under subpart EW (Financial arrangements rules), the amount is income of the person». Inland Revenue,
Individual income tax return guide IR3G 2026 (ird.govt.nz, read 3 Dec 2026), «Sale or maturity of financial
arrangements»: «Whether or not the exemption from the spreading method applies, you must do a 'wash-up'
calculation ... [when] a financial arrangement matures, is sold, remitted or transferred ... The calculation
ensures that the total gains or losses from the financial arrangement are brought to account. This applies in
every case - you do not have to be in the business of buying or selling financial arrangements». The sections of
subpart EW themselves were not readable on the legislation site. A `bonds` disposal therefore adds its gain to the
owner's income, taxed with the other income at the scale rates. -/
def financialArrangement : StackRule :=
  { name := "Financial arrangements: gain on the sale or maturity of a debt instrument (income)",
    statute := "Income Tax Act 2007 s. CC 3 (1) and subpart EW (base price adjustment on sale or maturity: Inland Revenue IR3G 2026); rates: Sch. 1 Part A (1.x model)",
    gainKinds := [.bonds],
    into := .interest }

def rules : List StackRule := [brightLine, financialArrangement]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard brightLine.gainRule.exemptAfterMonths == 24

end NzGlobal.Stack
