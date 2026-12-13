import BbGlobal.Social
import TaxKernel.WellFormed

/-! # Barbados 2026: employer National Insurance ceiling BBD 5,360 a month and Resilience and Regeneration Fund (2200)

National Insurance and Social Security Act Cap. 47 and NIS "Contribution Rates & Earnings Ceilings"
(https://www.nis.gov.bb/contribution-rates/):
- Insurable earnings ceiling for 2026: BBD 5,360.00 monthly (BBD 1,238.00 weekly), effective 1 January 2026
  (up from BBD 5,280.00 monthly / BBD 1,219.00 weekly in 2025).
- Private Sector Employees "R" employer rates: NI 6.75 %, Non-Contributory 2.00 %, Unemployment 0.75 %,
  Employment Injury 0.75 %, Severance 0.50 %, Training Levy 0.50 %, Health Service Contribution 1.50 % (total 12.75 %)
  up to the insurable earnings ceiling.
- Resilience and Regeneration Fund (Budgetary Proposals and Financial Statement March 2025, effective 1 April 2025):
  employer contribution of 0.25 % calculated on gross earnings (no ceiling). -/

namespace BbGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon

def nis26 : Contribution := Contribution.flatCapped "NIS, levies and Health Service Contribution (employer)" 1275 (5360 * 12)

-- provenance: property (well-formedness of the parameter record)
theorem nis26_valid : TaxKernel.Contribution.wf nis26 = true := by decide

def rrf26 : Contribution := { name := "Resilience and Regeneration Fund (employer)", sched := Schedule.flat 25 }

-- provenance: property (well-formedness of the parameter record)
theorem rrf26_valid : TaxKernel.Contribution.wf rrf26 = true := by decide

def sscF26 : Family := employerFamily "2200 NIS employer (private sector R)" [nis26, rrf26]
  "National Insurance and Social Security Act Cap. 47; NIS rate table (nis.gov.bb): employer 12.75 % (NI 6.75, NC 2, UE 0.75, EI 0.75, severance 0.5, training 0.5, HSC 1.5) to $5,360 a month from 1.1.2026, plus 0.25 % Resilience and Regeneration Fund on gross earnings from 1.4.2025"

def notes26 (g : CanonGlobal) : List String :=
  if g.household.adults.any (·.wages > 0) then
    ["2200 NIS employer (2026): private-sector R rates (12.75 %) to the $5,360 monthly ceiling from 1.1.2026 plus 0.25 % Resilience and Regeneration Fund on gross earnings from 1.4.2025; public-sector rows not modelled"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nis26.amount 50000 == 6375
#guard rrf26.amount 36000 == 90
#guard rrf26.amount 100000 == 250
#guard nis26.amount 100000 == 8200
#guard nis26.amount 1000000 == nis26.amount (5360 * 12)
#guard BbGlobal.Social.nis.amount 100000 == 8078

end BbGlobal.Y2026.Social

-- B4 contribution ceiling statute tests: begin (expected values: the ceiling and rate printed in the saved official text, arithmetic only; not the model's output)
-- provenance: statute (law/nis_earnings_ceiling_2026_20261211.txt (NISSS): "Effective January 1, 2026, the maximum insurable earnings ceiling will be as follows: $5,360 for monthly paid workers": 12 x 5,360 = 64,320, quoted): ceiling 64,320; earnings above 64,320 add nothing, 64,319 counts less
#guard BbGlobal.Y2026.Social.nis26.ticks 64321 == BbGlobal.Y2026.Social.nis26.ticks 64320 && BbGlobal.Y2026.Social.nis26.ticks 128640 == BbGlobal.Y2026.Social.nis26.ticks 64320
#guard decide (BbGlobal.Y2026.Social.nis26.ticks 64319 < BbGlobal.Y2026.Social.nis26.ticks 64320)
-- B4 contribution ceiling statute tests: end
