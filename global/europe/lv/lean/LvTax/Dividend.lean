import TaxKernel
import TaxKernel.Keys

namespace LvTax.Dividend
open TaxKernel

/-- IIN 9. panta 3.⁹ daļa, 15. panta 5.¹ daļa: the stated part of gross dividends received
from payouts made under UIN 4.². This is already included in the household's `dividends`. -/
def electedReceived (household : HouseholdLine) : Int :=
  let subtotal := ((household.raw.getObjVal? TaxKernel.K.«lvArt42DividendsReceived».name).bind (·.getInt?)).toOption.getD 0
  if household.year == 2026 && 0 < subtotal && subtotal ≤ household.dividends then subtotal else 0

def taxCents (year : Nat) (receivedCents : Int) : Int :=
  if year == 2026 then divR .halfUp (pos receivedCents * 6) 100 else 0 -- IIN 15. panta 5.¹ daļa: “nodokļa likmi sešu procentu apmērā”.

def scopeNote (household : HouseholdLine) : String :=
  if household.year == 2026 && (household.raw.getObjVal? TaxKernel.K.«lvArt42DividendsReceived».name).isOk then
    if electedReceived household > 0 then
      "IIN 15. panta 5.¹ daļa: tax on the stated UIN 4.² dividend receipts; other dividends retain the ordinary UIN-paid exemption assumption; low-tax jurisdictions not modelled"
    else "IIN 15. panta 5.¹ daļa: no qualifying positive subtotal within gross dividends; ordinary UIN-paid exemption assumed; low-tax jurisdictions not modelled"
  else "dividends assumed paid from profit taxed under the UIN likums (9. panta 1. daļas 2.1 punkts: exempt); from low-tax jurisdictions not modelled"

end LvTax.Dividend
