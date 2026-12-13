import TaxKernel

namespace LuTax.DividendWithholding
open TaxKernel

/-- LIR arts. 97(1)(1), 146(1)(1), 146(3), 147 and 148(1)–(2), 2025 and 2026.
`luOrdinaryDomesticDividends` states that the full gross amount is duly subject to the ordinary
withholding, borne by resident recipients, without an exception or art. 149(4a) relief.
This calculation covers collective assessment of dividends and rent, with no earned income or credits. -/
def amountC (household : HouseholdLine) (collective : Bool) (creditsC : Int) : Int :=
  if (household.year == 2025 || household.year == 2026) && collective &&
      household.bool? "luOrdinaryDomesticDividends" == some true &&
      creditsC == 0 && household.interest == 0 && household.capitalGains == 0 &&
      household.adults.all (fun adult => adult.wages == 0 && adult.selfEmployment == 0 && adult.pension == 0) then
    15 * pos household.dividends
  else 0

/-- LIR art. 154(1)(2), (6a): credit withholding against the assessment without refunding any excess. -/
def incomeTaxC (assessmentC surtaxC creditsC withholdingC : Int) : Int :=
  (if withholdingC > 0 then max assessmentC withholdingC else assessmentC) - surtaxC - creditsC

end LuTax.DividendWithholding
