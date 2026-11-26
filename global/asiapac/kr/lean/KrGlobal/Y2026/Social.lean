import KrGlobal.Social
import KrGlobal.Y2026.CompanyPension
import KrGlobal.Y2026.Other

/-! # Korea 2026: 국민연금 (employer)

국민연금법 부칙 제4조①1 (in force 2026-01-01): 9.5 % in 2026, half (4.75 %) on the employer; 기준소득월액 상한 6,370,000
January-June 2026 (the 2025-07 notice) and 6,590,000 from July 2026 (보건복지부고시 제2026-31호, 2026-02-02; research
kr.json entry 12 and errata 2026-11-22). Wages spread evenly over the year, as in 2025.

`employer`:'s 2026 건강보험 / 장기요양 family (`Y2026.Other.social`) plus 고용보험 실업급여, employer half 0.9 %
(고용보험료징수법 시행령 제12조①2, 1천분의 18, version in force from 2025-12-23, unchanged; errata 2026-11-22). The
고용안정·직업능력개발사업 premium (제12조①1, 0.25 % below 150 employees in 2025) actualcurrentDecree12(1)read:25/45/65/85per10000, with3yearsizegrandfather rule. Householddefaultbelow150retained; largercompanycategoriesrequirefacts. Builder3; y26bprimaryread26November2026. -/

namespace KrGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def npBase (w : Int) : Int := min (pos w / 2) 38220000 + min (pos w - pos w / 2) 39540000

def npF : Family :=
  { name := "2200 국민연금 (employer)", covers := [.sscEmployer],
    run := fun a g p => if g.entity == .company then
      CompanyPension.charges g
    else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "국민연금 (employer 4.75 %; cap 6.37 m a month to June, 6.59 m from July 2026)" a.wages npBase (fun b => divR .down (475 * b) BP)
          (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "국민연금법 art. 88; 부칙 제4조①1 (9.5 % in 2026, half); 기준소득월액 상한 6,370,000 (2025-07 to 2026-06), 6,590,000 (보건복지부고시 제2026-31호, from 2026-07-01)") }

def hh (w : Int) : CanonGlobal := { id := "h", household := { id := "h", adults := [{ age := 40, wages := w }] } }
/- 60 m: 2 850 000 (2025: 2 700 000); 120 m: 4.75 % x (38.22 m + 39.54 m) = 3 693 600 (2025: 4.5 % x 75.24 m = 3 385 800). -/
#guard ((npF.run [] (hh 60000000) []).map (·.due)) == [2850000]
#guard ((KrGlobal.Social.npF.run [] (hh 60000000) []).map (·.due)) == [2700000]
#guard ((npF.run [] (hh 120000000) []).map (·.due)) == [3693600]
#guard ((KrGlobal.Social.npF.run [] (hh 120000000) []).map (·.due)) == [3385800]

def employer : Family :=
  { Other.social with
    run := fun x g p => Other.social.run x g p ++ (if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "고용보험 실업급여 (employer 0.9 %)" a.wages pos (fun b => divR .down (90 * b) BP) (event := s!"adult {k + 1}")
          (level := .social) (bearer := .employer) (statute := "고용보험료징수법 시행령 제12조①2 (1천분의 18, half each; version in force from 2025-12-23, unchanged for 2026)")) ++ (if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "고용안정·직업능력개발사업 보험료 (employer 0.25 %)" a.wages pos (fun b => divR .down (25 * b) BP)
          (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
          (statute := "Currentofficial 고용보험료징수법 시행령 제12조①1가:25/10000 below150employees; actualclause read26November2026; employerassumedbelow150; larger/prioritysupport/grandfathercategoriesrequirefacts")) }

def unsupported (g : CanonGlobal) : List String :=
  if g.entity != .company && g.household.adults.any (·.wages > 0) then
    ["2200 고용안정·직업능력개발사업 보험료:readDecree12(1)25/45/65/85per10000; householdemployerassumedbelow150employees, size/prioritysupport/grandfatherfactsnotprovided"] else []

/- 50 m: 건강보험 1 797 500, 장기요양 236 200, 실업급여 450 000. -/
#guard ((employer.run [] (hh 50000000) []).map (·.due)) == [1797500, 236200, 450000, 125000]

end KrGlobal.Y2026.Social
