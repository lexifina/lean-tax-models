import TaxKernel.Global.Master

/-!
# UkGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace UkGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Corporation tax" -/
def CorporationTax : ChargeId := ⟨"UkGlobal.CorporationTax"⟩

/-- the employer contributions on a company's payroll (Social.companyCharges, event "payroll") -/
def EmployerPayrollContribution : ChargeId := ⟨"UkGlobal.EmployerPayrollContribution"⟩

/-- L057 (reviewer D16 2026-12-12): the charge printed as "Small profits limits shared with associated companies" (the
`assoc` concept of `CxeConcepts`, 2025 and 2026 parameters) -/
def AssociatedCompaniesSharedLimits : ChargeId := ⟨"UkGlobal.AssociatedCompaniesSharedLimits"⟩

/-- L057 (reviewer D16 2026-12-12): the charge printed as "Income tax on dividend income (stacked on the 1.x model)"
(`CapitalIncome.chargesOf`, `Y2026.CapitalIncome.chargesOf26`) -/
def DividendIncomeStacked : ChargeId := ⟨"UkGlobal.DividendIncomeStacked"⟩

/-- L057 (reviewer D16 2026-12-12): the charge printed as "Income tax on property income (stacked on the 1.x model; exempt
when gross rent does not exceed £1,000)" (`CapitalIncome.chargesOf`, `Y2026.CapitalIncome.chargesOf26`) -/
def PropertyIncomeStacked : ChargeId := ⟨"UkGlobal.PropertyIncomeStacked"⟩

/-- L057 (reviewer D18 2026-12-13): the charges printed as "Capital gains tax (disposals...)" (the `gains` family of
`Periods`: Capital, Y2024/Y2026 Capital, Cover, Cover2) -/
def CapitalGainsTax : ChargeId := ⟨"UkGlobal.CapitalGainsTax"⟩

end UkGlobal.ChargeIds
