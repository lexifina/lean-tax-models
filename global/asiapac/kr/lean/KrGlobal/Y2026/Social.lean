import KrGlobal.Social
import KrGlobal.Y2026.CompanyPension
import KrGlobal.Y2026.Other

/-! # Korea 2026: 국민연금 (employer)

국민연금법 부칙 제4조①1 (in force 2026-01-01): 9.5 % in 2026, half (4.75 %) on the employer; 기준소득월액 상한 6,370,000
January-June 2026 (the 2025-07 notice) and 6,590,000 from July 2026 (보건복지부고시 제2026-31호, 2026-02-02; research
kr.json entry 12 and errata 2026-11-22, A). Wages spread evenly over the year, as in 2025.

`employer`: builder 1's 2026 건강보험 / 장기요양 family (`Y2026.Other.social`) plus 고용보험 실업급여, employer half 0.9 %
(고용보험료징수법 시행령 제12조①2, 1천분의 18, version in force from 2025-12-23, unchanged; errata 2026-11-22, A). The
고용안정·직업능력개발사업 premium (제12조①1, 0.25 % below 150 employees in 2025) actualcurrentDecree12(1)read:25/45/65/85per10000, with3yearsizegrandfather rule. Householddefaultbelow150retained; largercompanycategoriesrequirefacts. Builder3; y26bprimaryread26November2026. -/

namespace KrGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

/-- 보건복지부고시 제2025-24호 1.가/나 "하한액 : 400천원 나. 상한액 : 6,370천원 2. 적용기간 : 2025년도 7월분부터 2026년도 6월분까지"
    (law/mohw_notice_2025-24_pension_limits.txt): floor and ceiling for January-June 2026. -/
def npFloorH1 : Int := 400000
def npCeilH1 : Int := 6370000
/-- 보건복지부고시 제2026-31호 1.가/나 "하한액 : 410천원 나. 상한액 : 6,590천원 2. 적용기간 : 2026년도 7월분부터 2027년도 6월분까지"
    (law/mohw_notice_2026-31_pension_limits.html): floor and ceiling for July-December 2026. -/
def npFloorH2 : Int := 410000
def npCeilH2 : Int := 6590000

/-- NPADecree5 and MOHW2025-24/2026-31: standard monthly earnings are cut to1000won,
    then floored/capped in each January-June/July-December2026period.
    Original dated Korean/URLs/hashes: owners/KR/NPS_CONTRIBUTIONS_LAW15.md. -/
def npBase (w : Int) : Int :=
  if w <= 0 then 0 else
  let monthly := w / 12 / 1000 * 1000
  6 * clamp npFloorH1 npCeilH1 monthly + 6 * clamp npFloorH2 npCeilH2 monthly

def npF : Family :=
  { name := "2200 국민연금 (employer)", covers := [.sscEmployer],
    run := fun a g p => if g.entity == .company then
      CompanyPension.charges g
    else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "국민연금 (employer 4.75 %; cap 6.37 m a month to June, 6.59 m from July 2026)" a.wages (fun w => if a.age >= 60 then 0 else npBase w)
          (fun _ => if a.age >= 60 then 0 else CompanyPension.annual a.wages)
          (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "NPA8(1)/(2),20903 supplement4(1)(1), effective2026-01-01: employer475/10000, ordinarymembershipbelow60; EnforcementDecree5 monthly1000won truncation; MOHW2025-24 Jan-Jun floor400000/ceiling6370000, MOHW2026-31 Jul-Dec floor410000/ceiling6590000") }

def hh (w : Int) : CanonGlobal := { id := "h", household := { id := "h", adults := [{ age := 40, wages := w }] } }
/- 60 m: 2 850 000 (2025: 2 700 000); 120 m: 4.75 % x (38.22 m + 39.54 m) = 3 693 600 (2025: 4.5 % x 75.24 m = 3 385 800). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((npF.run [] (hh 60000000) []).map (·.due)) == [2850000]
#guard ((KrGlobal.Social.npF.run [] (hh 60000000) []).map (·.due)) == [2700000]
#guard ((npF.run [] (hh 120000000) []).map (·.due)) == [3693600]
#guard ((KrGlobal.Social.npF.run [] (hh 120000000) []).map (·.due)) == [3385800]

def employer : Family :=
  { Other.social with
    run := fun x g p => Other.social.run x g p ++ (if g.entity == .company then [] else
      let isOecd := g.household.str? "krConvention" == some "oecd"
      (g.household.adults.zipIdx.filter fun (a, k) => a.wages > 0 && (isOecd || !KrTax.eiExempt65 2026 a.age (KrGlobal.Social.adultHiredBefore65 g k))).map fun (a, k) =>
        charge .sscEmployer "고용보험 실업급여 (employer 0.9 %)" a.wages pos (fun b => divR .down (90 * b) BP) (event := s!"adult {k + 1}")
          (level := .social) (bearer := .employer) (statute := "고용보험법 제10조② (65세 이후 고용 실업급여 면제); 고용보험료징수법 시행령 제12조①2 (1천분의 18, half each; version in force from 2025-12-23, unchanged for 2026)")) ++ (if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "고용안정·직업능력개발사업 보험료 (employer 0.25 %)" a.wages pos (fun b => divR .down (25 * b) BP)
          (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
          (statute := "Currentofficial 고용보험료징수법 시행령 제12조①1가:25/10000 below150employees; actualclause read26November2026; employerassumedbelow150; larger/prioritysupport/grandfathercategoriesrequirefacts")) ++ (if g.entity == .company then [] else
      let iacBp := KrGlobal.Social.iacRateBp g
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "산재보험 (employer 1.47 % average: 1.41 % + 0.06 % commuting)" a.wages pos (fun b => divR .down (iacBp * b) BP)
          (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
          (statute := "고용보험 및 산업재해보상보험의 보험료징수 등에 관한 법률 §§13①2, 13⑤, 14③, 14⑦; 고용노동부고시 제2025-91호 (2026 사업종류별 평균 1.41 % + 출퇴근재해 전 업종 0.06 %)")) }

def unsupported (g : CanonGlobal) : List String :=
  if g.entity != .company && g.household.adults.any (·.wages > 0) then
    ["2026household employer pension: steady full-year declared monthly earnings, ordinary workplace membership below60 including under18unlessoptedout; membership exceptions, changed employment and monthlybill117ten-won settlement not represented",
     "2200 고용안정·직업능력개발사업 보험료:readDecree12(1)25/45/65/85per10000; householdemployerassumedbelow150employees, size/prioritysupport/grandfatherfactsnotprovided",
     "2200 산재보험: 고용노동부고시 제2025-91호 2026 사업종류별 평균 1.41 % + 출퇴근재해 0.06 % (industry rate via krIacIndustryRateBp; merit rating §15② not modelled)"] else []

/- 50 m: 건강보험 1 797 500, 장기요양 236 200, 실업급여 450 000, 고용안정 125 000, 산재보험 735 000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((employer.run [] (hh 50000000) []).map (·.due)) == [1797500, 236200, 450000, 125000, 735000]

-- Same source/ordinarymembership as2025, with independently read2026figures.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((npF.run [] (hh 1) []).map (·.due)) == [230850]
#guard ((npF.run [] { (hh 50000000) with household := { id := "h", adults := [{ age := 60, wages := 50000000 }] } } []).map (·.due)) == [0]
#guard npBase 1 == 4860000

end KrGlobal.Y2026.Social
