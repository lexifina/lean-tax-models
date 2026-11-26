import GdGlobal.Y2026.PitLine
import GdGlobal.Capital

/-! # Grenada 2026: the stacked capital-income family rebuilt on the 2026 PIT

PATTERN 2: a `withStack` family priced on the 2025 PIT is never `.same`; here it is rebuilt on the 2026 PIT copy
(`GdTax26`, patched only in the employee NI, which is not income tax). The 1.x model does not tax interest, dividends,
rents or gains ("not modelled"), so the stacked tax is 0 in both years (B: Budget Statement 2026
announces no income-tax measure). -/

namespace GdGlobal.Y2026
open TaxKernel TaxKernel.Global AmerCommon GdGlobal

def capF26 : Family :=
  stackFamily (fun args c => jsonIncomeTax ((GdTax26.country.computeWith args c).toJson))
    "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax); 2026: Income Tax Act Cap. 149 Fifth Schedule unchanged"

#guard capF26.name == GdGlobal.Capital.capF.name
#guard (capF26.run [] { id := "g", household := { id := "g" } } []).length == 0

end GdGlobal.Y2026
