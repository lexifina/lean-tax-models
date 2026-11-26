import BbGlobal.Social

/-! # Barbados 2026: employer National Insurance ceiling BBD 5,360 a month (2200)

(A for 2026): the National Insurance Office notice "Increase in earnings ceiling 2026" sets the
insurable-earnings ceiling at BBD 5,360 a month for monthly paid workers from 1.1.2026 (BBD 1,238 a week from 5.1.2026), from BBD 5,280 (1,219 a week) in 2025;
the employer rates (NI 6.75, Non-Contributory 2.00, Unemployment 0.75, Employment Injury 0.75, Severance 0.50, Training 0.50, HSC 1.50: 12.75 %) are unchanged
(PwC Barbados 9.10.2026 agrees). The Resilience and Regeneration Fund (0.25 % of gross earnings, no ceiling) stays outside the charge, as in 2025. -/

namespace BbGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon

def nis26 : Contribution := Contribution.flatCapped "NIS, levies and Health Service Contribution (employer)" 1275 (5360 * 12)

def sscF26 : Family := employerFamily "2200 NIS employer (private sector R)" [nis26]
  "NIS rate table: employer 12.75 % (NI 6.75, NC 2, UE 0.75, EI 0.75, severance 0.5, training 0.5, HSC 1.5) to $5,360 a month from 1.1.2026 (NIO notice, Increase in earnings ceiling 2026; $5,280 in 2025)"

def notes26 (g : CanonGlobal) : List String :=
  if g.household.adults.any (·.wages > 0) then
    ["2200 NIS employer (2026): private-sector R rates to the $5,360 monthly ceiling from 1.1.2026; the Resilience and Regeneration Fund (0.25 % of gross earnings) is not charged (lower bound); public-sector rows not modelled"]
  else []

#guard nis26.amount 50000 == 6375
#guard nis26.amount 100000 == 8200
#guard nis26.amount 1000000 == nis26.amount (5360 * 12)
#guard BbGlobal.Social.nis.amount 100000 == 8078

end BbGlobal.Y2026.Social
