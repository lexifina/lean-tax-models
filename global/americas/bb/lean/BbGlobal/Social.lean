import BbGlobal.Pit
import TaxKernel.WellFormed

/-!
# Barbados 2025: employer National Insurance and levies (2200)

Source: National Insurance and Social Security Service, "Contribution Rates & Earnings Ceilings" (nis.gov.bb, the 1.x
builder's copy read 2026-11-20, `world/B13-caribbean/bb/law/nis_gov_bb_contribution-rates_2026-11-20.html`), an
official secondary source for the rates under the National Insurance and Social Security Act Cap. 47 and its
Regulations: grade B. Private Sector Employees "R", Employer %: National Insurance 6.75, Non-Contributory 2.00,
Unemployment 0.75, Employment Injury 0.75, Severance 0.50, Training Levy 0.50, Health Service Contribution 1.50 (total
12.75); "Resilience & Regeneration" employer 0.25 % "from April 1, 2025". Ceiling 2025 (1.x model): $5,280 a month.
-/

namespace BbGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon BbGlobal

def nis : Contribution := Contribution.flatCapped "NIS, levies and Health Service Contribution (employer)" 1275 (5280 * 12)

-- provenance: property (well-formedness of the parameter record)
theorem nis_valid : TaxKernel.Contribution.wf nis = true := by decide
def sscF : Family := employerFamily "2200 NIS employer (private sector R)" [nis] "NIS rate table: employer 12.75 % (NI 6.75, NC 2, UE 0.75, EI 0.75, severance 0.5, training 0.5, HSC 1.5) to $5,280 a month"

def families : List Family := [sscF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0)) "employer contributions at the private-sector R rates to the $5,280 monthly ceiling (Health Service Contribution and levies assumed under the same ceiling); Resilience & Regeneration 0.25 % from 1 April 2025 not charged (lower bound); public-sector rows not modelled"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nis.amount 100000 == 8078
#guard nis.amount 50000 == 6375

end BbGlobal.Social

-- B4 contribution ceiling statute tests: begin (expected values: the ceiling and rate printed in the saved official text, arithmetic only; not the model's output)
-- provenance: statute (law/nis_rrf_2025_20261211.txt (National Insurance and Social Security Service): "NIS related Earnings should continue to be submitted up to the maximum NIS earnings ceiling which is $5,280 for monthly paid employees": 12 x 5,280 = 63,360, quoted): ceiling 63,360; earnings above 63,360 add nothing, 63,359 counts less
#guard BbGlobal.Social.nis.ticks 63361 == BbGlobal.Social.nis.ticks 63360 && BbGlobal.Social.nis.ticks 126720 == BbGlobal.Social.nis.ticks 63360
#guard decide (BbGlobal.Social.nis.ticks 63359 < BbGlobal.Social.nis.ticks 63360)
-- B4 contribution ceiling statute tests: end
