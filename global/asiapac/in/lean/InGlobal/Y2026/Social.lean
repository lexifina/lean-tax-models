import InGlobal.Social

/-!
# India key2026: representative employer pension contributions
Read officialGazette274111 S.O.3580(E): eight-and-one-third percent payable everymonth,
from29June2026. Read officialGazette276299 S.O.5109(E): ChapterIII monthly wageceiling
25000 frompublication17September2026. Read membershipadditionG.S.R.847(E).
For uniformmonthlywages, cap eachperiod atitsmonthlyceiling beforeadding; a singleannualmin
fails for wagesbetween180000 and300000 peryear. Retain833/10000 before29June as2025rate.
June/September dayallocation, existing-member eligibility, monthly/finalrounding andfullprincipal
G.S.R.527(E) remain carried forward, 2026 unverified. Companypayroll notcomputed.
The publicMinistryOct25FAQ121 confirms25000ceiling/date, notEPSallocationdetails.
-/

namespace InGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- FY 2026-27 annual EPS wage cap in rupees. -/
def epsCap26 : Int := 15000 * 5 + (15000 * 16 + 25000 * 14) / 30 + 25000 * 6

/-- Uniform monthly wages; periods are2+28/30 months at the retained833/10000,
2+18/30 months at1/12 under the oldceiling, and6+14/30 months at1/12 under the newceiling.
Dayallocation and finalwhole-unit rounding remain explicitly unverified conventions. -/
def epsDue26 (w : Int) : Int :=
  let low := min (pos w) 180000
  let high := min (pos w) 300000
  divR .down (low * 414912 + high * 485000) 10800000

def eps26 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "Pension Fund employer contribution (dated monthly ceiling and rate)" a.wages
          id epsDue26 (event := s!"adult {k + 1}") (level := .social)
          (bearer := .employer) (statute := "Read officialGazette274111 S.O.3580(E): monthly8-and-one-third percent from29June2026; read276299 S.O.5109(E): monthlyChapterIII ceiling25000 from17September2026; read276595 G.S.R.847(E) membershipadditionfrom17September. Representativeuniformmonthlywages nowcapped separatelybyperiod, notminofannualwagesandannualcap. Existing2025rate833/10000 before29June, June/September calendar-dayallocation, eligibleexisting-member assumption andfinalwhole-unitrounding carried forward, 2026 unverified. Fullprincipal527(E) member/monthlywage/rounding text unread. Monthweights88/30 oldrateoldcap,78/30 exactrateoldcap,194/30 exactratenewcap; companypayrollnotcomputed.")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard epsCap26 == 244666
-- Uniformmonthlywages240000:17692 using the qualifiedperiodassumptions (2025key14994).
#guard (eps26.run [] { id := "t", household := { id := "t", adults := [{ wages := 240000 }] } } []).map (·.due) == [17692]
#guard (InGlobal.Social.fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 240000 }] } } []).map (·.due) == [14994]
-- Uniformmonthlywages600000:20387 using the qualifiedperiodassumptions (2025key14994).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (eps26.run [] { id := "t", household := { id := "t", adults := [{ wages := 600000 }] } } []).map (·.due) == [20387]
#guard (InGlobal.Social.fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 600000 }] } } []).map (·.due) == [14994]

/- O3C: wages 250000 a year, the model's period weights (88/30 months at 833/10000 and 78/30 at 1/12 under the
15000 monthly ceiling, 194/30 at 1/12 under the 25000 ceiling, as stated in the docstring above):
low = min 250000 180000 = 180000, high = min 250000 300000 = 250000;
(180000 x 414912 + 250000 x 485000) / 10800000 = (74684160000 + 121250000000) / 10800000 = 18142.05 -> 18142. -/
-- provenance: independent (arithmetic on the S.O.3580(E) / S.O.5109(E) period weights stated in the docstring)
#guard epsDue26 250000 == 18142

end InGlobal.Y2026
