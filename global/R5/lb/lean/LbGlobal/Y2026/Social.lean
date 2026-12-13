import LbGlobal.Social

/-! # Lebanon 2026: NSSF employee & employer contributions with the 2026 ceilings (2100 & 2200)

Research `y2026/research/lb.json` entry 2 (reviewer RC1, PwC Lebanon reviewed 1.7.2026, B): the monthly ceiling of the sickness and
maternity branch is LBP 120,000,000 from August 2025 (Decree 887 of 14/08/2025, memo 805) and the family allowance ceiling LBP
18,000,000 from 1 July 2025 (Decree 422 of 10/06/2025, memo 793); both hold for all of 2026, so the yearly caps of an even monthly
wage are 12 x 120 m and 12 x 18 m (2025: 7 x 90 m + 5 x 120 m and 6 x 12 m + 6 x 18 m). The rates are those of the 2025 model
(Decree 5101/2001 art. 2: 7 % employer + 2 % employee; Decree 5102/2001 art. 2: 6 %; Decree 2951/1965 art. 1: 8.5 %) and no 2026
rate decree was enacted.

Monitor (MC8, 2026-11-24): Decree 2923 of 24/04/2026 (Official Gazette no. 19 of 30/04/2026), applied by NSSF information memo
831 of 04/05/2026 (cnss.gov.lb), raised the family allowance ceiling to LBP 28,000,000 a month from 1 May 2026 (instead of
18,000,000), so the 2026 yearly cap is 4 x 18 m + 8 x 28 m = 296 m. As in 2025, a monthly ceiling that changes during the year
is applied as the sum of the year's ceilings, exact for a monthly wage above both ceilings. -/

namespace LbGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common LbGlobal

def sickCap26 : Int := 12 * 120000000
def famCap26 : Int := 4 * 18000000 + 8 * 28000000

def socialEmployee26 : Family :=
  { name := "2100 NSSF employee contributions", covers := [.sscEmployee],
    run := fun _ g _ =>
      employeeOn "اشتراك ضمان المرض والأمومة (المضمون)"
        "Decree 5101/2001 art. 2: 2 % employee share; ceiling LBP 120 m a month all year (Decree 887/2025, memo 805)" 200 sickCap26 g }

def social26 : Family :=
  { name := "2200 NSSF employer contributions", covers := [.sscEmployer],
    run := fun _ g _ =>
      employerOn "اشتراك ضمان المرض والأمومة (صاحب العمل)"
        "Decree 5101/2001 art. 2: 7 %; ceiling LBP 120 m a month all year (Decree 887/2025, memo 805; PwC Lebanon 1.7.2026)" 700 sickCap26 g
      ++ employerOn "اشتراك التقديمات العائلية والتعليمية"
        "Decree 5102/2001 art. 2: 6 %; ceiling LBP 18 m a month to 30.4.2026 (Decree 422/2025, memo 793) and 28 m from 1.5.2026 (Decree 2923 of 24.4.2026, OG 19 of 30.4.2026; NSSF memo 831 of 4.5.2026)" 600 famCap26 g
      ++ employerEosOn "اشتراك تعويض نهاية الخدمة"
        "Decree 2951/1965 art. 1: 8.5 %; no ceiling (SSC art. 68(3)); ceases at age 64 (SSC art. 73(1)); Law 319/2023 art. 12" 850 g }

def notes26 (g : CanonGlobal) : List String := socialUnsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sickCap26 == 1440000000
#guard famCap26 == 296000000
-- the 2026 caps are above the 2025 yearly caps (1,230 m and 180 m)
#guard sickCap26 > sickCap && famCap26 > famCap
#guard divR .down (200 * sickCap26) BP == 28800000
#guard divR .down (700 * sickCap26) BP + divR .down (600 * famCap26) BP == 100800000 + 17760000

end LbGlobal.Y2026

-- B6 statute tests: begin (Lebanese pounds, 2026 employees; expected values by arithmetic from the anchored rate and ceiling (LbGlobal/Anchors.lean); not the model's output)
/- Decree 5101/2001 art. 2: sickness and maternity 2 % on the insured; ceiling LBP 120 000 000 a month (Decree 887/2025).
   pay 50 000 000 a month: 2 % x 600 000 000 = 12 000 000; at the ceiling 120 000 000 a month: 28 800 000;
   120 000 001 a month: capped, 28 800 000. -/
-- provenance: statute (Decree 5101/2001 art. 2 2 %, Decree 887/2025 ceiling, via anchor anchor_LbGlobal_Y2026_socialEmployee26)
#guard (LbGlobal.Y2026.socialEmployee26.run [] { id := "t", year := 2026, household := { id := "t", year := 2026, adults := [{ wages := 12 * 50000000 }] } } []).map (·.due) == [12000000]
#guard (LbGlobal.Y2026.socialEmployee26.run [] { id := "t", year := 2026, household := { id := "t", year := 2026, adults := [{ wages := 12 * 120000000 }] } } []).map (·.due) == [28800000]
#guard (LbGlobal.Y2026.socialEmployee26.run [] { id := "t", year := 2026, household := { id := "t", year := 2026, adults := [{ wages := 12 * 120000001 }] } } []).map (·.due) == [28800000]
-- B6 statute tests: end
