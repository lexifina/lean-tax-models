import TaxKernel.Global.Master

/-!
# BdGlobal.ChargeIds (L057, reviewer D18 2026-12-13)

The typed identities of the charges a later rule of the model picks (`Periods.headings` family selector). The rule
that makes the charge sets it (`charge … (chargeId := some <constant>)`); the selector tests `c.isId`, never the text of
`c.tax`, which stays the printed label. Never printed.
-/

namespace BdGlobal.ChargeIds
open TaxKernel.Global

/-- the charges printed as "Financial-institution income tax: ..." (Corporate.annualIncomeCharges, bank flag) -/
def FinancialInstitutionIncomeTax : ChargeId := ⟨"BdGlobal.FinancialInstitutionIncomeTax"⟩

end BdGlobal.ChargeIds
