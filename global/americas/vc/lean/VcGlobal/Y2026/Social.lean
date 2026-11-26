import VcGlobal.Social

/-!
# Saint Vincent and the Grenadines 2026: employer National Insurance (2200)

NIS reform step from 1 January 2026: contributions 13 -> 14 % of insurable earnings, employee 6 -> 6.5 %, employer
7 -> 7.5 %; ceiling $5,200 a month ($62,400 a year) unchanged. Sources: the NIS Employers'
Guide live page (fetched 2026-11-21,: 14 %, employee 6.5 %, employer 7.5 %),
the gov.vc release of the NIS Executive Director (increase "in effect since January 1st, 2026") and Deloitte St Vincent
Highlights 2026 (updated January 2026: 7.5 % / 6.5 %, ceiling XCD 5,200 a month).
-/

namespace VcGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon VcGlobal

def nis26 : Contribution := Contribution.flatCapped "National Insurance (employer)" 750 62400
def sscF26 : Family := employerFamily "2200 National Insurance employer" [nis26] "NIS reform step from 1.1.2026 (NIS Employers' Guide 2026; gov.vc NIS release): employer 7.5 % of insurable earnings up to $62,400 a year"

def families : List Family := [sscF26]

def notes26 (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "employer NIS 7.5 % to $62,400 a year from 1.1.2026 (NIS Employers' Guide 2026, gov.vc release; secondary official sources); the employment-injury-only 0.5 % for employees outside the pension branch not distinguished"

-- the changed rate, 2026 and 2025: wages 50,000: 3,750 vs 3,500; above the ceiling: 4,680 vs 4,368
#guard nis26.amount 50000 == 3750
#guard VcGlobal.Social.nis.amount 50000 == 3500
#guard nis26.amount 100000 == 4680
#guard VcGlobal.Social.nis.amount 100000 == 4368

end VcGlobal.Y2026.Social
