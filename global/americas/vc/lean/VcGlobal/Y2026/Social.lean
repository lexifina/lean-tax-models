import VcGlobal.Social
import TaxKernel.WellFormed

/-!
# Saint Vincent and the Grenadines 2026: employer National Insurance (2200; builder B15)

NIS reform step from 1 January 2026: contributions 13 -> 14 % of insurable earnings, employee 6 -> 6.5 %, employer
7 -> 7.5 %; ceiling $5,200 a month ($62,400 a year) unchanged. Sources (research vc 14, reviewer R16, B): the NIS Employers'
Guide live page (fetched 2026-11-21, `americas/vc/law/nis_employers_guide.txt`: 14 %, employee 6.5 %, employer 7.5 %),
the gov.vc release of the NIS Executive Director (increase "in effect since January 1st, 2026") and Deloitte St Vincent
Highlights 2026 (updated January 2026: 7.5 % / 6.5 %, ceiling XCD 5,200 a month).
-/

namespace VcGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon VcGlobal

def nis26 : Contribution := Contribution.flatCapped "National Insurance (employer)" 750 62400

-- provenance: property (well-formedness of the parameter record)
theorem nis26_valid : TaxKernel.Contribution.wf nis26 = true := by decide
def sscF26 : Family := employerFamily "2200 National Insurance employer" [nis26] "NIS reform step from 1.1.2026 (NIS Employers' Guide 2026; gov.vc NIS release): employer 7.5 % of insurable earnings up to $62,400 a year"

def families : List Family := [sscF26]

def notes26 (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "employer NIS 7.5 % to $62,400 a year from 1.1.2026 (NIS Employers' Guide 2026, gov.vc release; secondary official sources, B); the employment-injury-only 0.5 % for employees outside the pension branch not distinguished"

-- the changed rate, 2026 and 2025: wages 50,000: 3,750 vs 3,500; above the ceiling: 4,680 vs 4,368
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nis26.amount 50000 == 3750
#guard VcGlobal.Social.nis.amount 50000 == 3500
#guard nis26.amount 100000 == 4680
#guard VcGlobal.Social.nis.amount 100000 == 4368

end VcGlobal.Y2026.Social

-- B4 contribution ceiling statute tests: begin (expected values: the ceiling and rate printed in the saved official text, arithmetic only; not the model's output)
-- provenance: statute (law/nis_employers_guide.txt (NIS employers guide, current): "the employer pays 7.5%. Insurable earnings will correspond to all earnings up to $62, 400.00 per year", quoted): ceiling 62,400, rate 7.5 %: ticks (rate bp x earnings) at 62,399 / 62,400 / 62,401 = 46,799,250 / 46,800,000 / 46,800,000; earnings above 62,400 add nothing, 62,399 counts less
#guard VcGlobal.Y2026.Social.nis26.ticks 62399 == 46799250
#guard VcGlobal.Y2026.Social.nis26.ticks 62400 == 46800000
#guard VcGlobal.Y2026.Social.nis26.ticks 62401 == 46800000
#guard VcGlobal.Y2026.Social.nis26.ticks 62401 == VcGlobal.Y2026.Social.nis26.ticks 62400 && VcGlobal.Y2026.Social.nis26.ticks 124800 == VcGlobal.Y2026.Social.nis26.ticks 62400
#guard decide (VcGlobal.Y2026.Social.nis26.ticks 62399 < VcGlobal.Y2026.Social.nis26.ticks 62400)
-- B4 contribution ceiling statute tests: end
