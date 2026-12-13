import MxTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MxTax
open Lean TaxKernel

/-- LISR art. 113-E «TABLA MENSUAL»: MXN 25,000.00 / 1.00 %, 50,000.00 / 1.10 %,
83,333.33 / 1.50 %, 208,333.33 / 2.00 %, 3,500,000.00 / 2.50 %. Amounts are in centavos;
the rate applies to all cash received in the month, not just the excess. -/
def rentalResicoMonthlyBp (receipts : Int) : Int :=
  if receipts ≤ 2500000 then 100
  else if receipts ≤ 5000000 then 110
  else if receipts ≤ 8333333 then 150
  else if receipts ≤ 20833333 then 200
  else 250

/-- LISR arts. 113-E, 134 and 152, RMF 2025 and 2026 rules 3.13.7–3.13.8 and CFF art. 20. The adult's
`mxResicoRental.eligible` declares a valid election (including statutory residence, ownership,
filing and annualisation requirements), solely eligible leasing, and any real interest assessed
annually. Use actual CFDI rent receipts excluding VAT in twelve monthly centavo entries, and
declare the applicable prior-year combined income in pesos. This path assumes no retentions,
deductions or joint ownership; it estimates the gross tax, not a balance after credits. -/
def rentalResicoPayment (c : HouseholdLine) (adult : Json) (interest : Int) : Option Int := do
  if c.adults.length != 1 || c.rentalIncome ≤ 0 || interest < 0 ||
      c.rentalIncome + interest > 3500000 || c.dividends != 0 || c.capitalGains != 0 ||
      c.charitable != 0 || c.pensionContributions != 0 then none else
  let [person] := c.adults | none
  if person.wages != 0 || person.pension != 0 || person.selfEmployment != 0 ||
      TaxKernel.K.«mxSelfEmploymentRevenue».int adult != 0 || (adult.getObjVal? TaxKernel.K.«businessPeriods».name).isOk ||
      (adult.getObjValAs? String "mxRegime").toOption != some "resico" then none else
  let detail ← (adult.getObjVal? TaxKernel.K.«mxResicoRental».name).toOption
  if (detail.getObjValAs? Bool "eligible").toOption != some true then none else
  let prior ← (detail.getObjValAs? Int "priorYearCombinedIncomePesos").toOption
  let monthly ← (detail.getObjValAs? (List Int) "monthlyReceiptsCentavos").toOption
  if prior < 0 || prior > 3500000 || monthly.length != 12 || monthly.any (· < 0) ||
      monthly.foldl (· + ·) 0 != cts c.rentalIncome then none else
  some (monthly.foldl (fun total receipts =>
    total + cffPesos (ticksToCentavos (receipts * rentalResicoMonthlyBp receipts))) 0)

end MxTax
