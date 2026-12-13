import KrGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Korea 2025: employer social insurance and the employee-based resident tax (2200, 3000)
Employer shares (B, official 2025 tables): 국민연금 4.5 % (국민연금법 art. 88; monthly income cap 6,170,000 for July 2024 - June 2025 and 6,370,000 for July 2025 - June
2026: session 12, see below); 건강보험 3.545 % (국민건강보험법 art. 73, 시행령 art. 44: 7.09 %); 장기요양 12.95 % of the health premium (0.4591 %);
고용보험 0.9 % + 고용안정 0.25 % (< 150 employees). 지방세법 art. 84-3 (1) (A): 주민세 종업원분 "종업원 급여총액의 1천분의 5",
art. 84-4: not levied when the monthly average payroll ≤ 50 × the decree amount (360만: 1.8억 a month).

Session 12 (registry sample): the pension cap had been applied as 6,170,000 a month all year (74.04 m), labelled "from
2025-07". The cap changes every July: 6,170,000 for July 2024 - June 2025 and 6,370,000 for July 2025 - June 2026 (PwC
Worldwide Tax Summaries, Korea individual other taxes, Internet Archive 2025-04-25 (reviewed 23 Dec 2024) and 2025-12-16
(reviewed 28 Jul 2025): secondary, B; the 보건복지부 고시 was not reached). The year's wages are spread evenly: half against
6 x 6,170,000 = 37,020,000, half against 6 x 6,370,000 = 38,220,000 (`npF`). Health 7.09 % and long-term care (8.008 % with
it, employer 4.004 %) confirmed by the same source.
-/

namespace KrGlobal.Social
open TaxKernel TaxKernel.Global

/-- 2025 employer 건강보험료 상한 (국민건강보험법 §69⑥·§76①, 시행령 §32·§44①, 보건복지부고시 제2024-289호 제2조 제1호:
    보수월액보험료 상한 9,008,340원/월, 사용자 부담 4,504,170원/월 = 연 54,050,040원;
    held `owners/KR/sources/nhis_health_limit_body2025_26.response.gz`, sha256 `ab49085eb99c85c04e31187e2cf2206d8f243041a0fa4882982cb8f9492c0a28`). -/
def healthEmployer2025 (b : Int) : Int := min (divR .down (3545 * pos b) 100000) KrTax.healthCapAnnual2025

/-- 2025 employer 장기요양보험료 (노인장기요양보험법 §9①, 시행령 §4: 건강보험료 × 0.9182 % / 7.09 %). -/
def ltcEmployer2025 (b : Int) : Int := divR .down (9182 * healthEmployer2025 b) 70900

def adultMonthlyHours (g : CanonGlobal) (k : Nat) : Option Int :=
  let optInt (j : Lean.Json) (key : String) : Option Int :=
    match j.getObjVal? key with | .ok (.num n) => some (numToInt n) | _ => none
  let rawA := (TaxKernel.K.«adults».arr g.household.raw).getD k Lean.Json.null
  match optInt rawA TaxKernel.K.«monthlyHours».name with
  | some h => some h
  | none => match optInt g.household.raw TaxKernel.K.«monthlyHours».name with
    | some h => some h
    | none => optInt g.raw TaxKernel.K.«monthlyHours».name

def adultHiredBefore65 (g : CanonGlobal) (k : Nat) : Bool :=
  let rawA := (TaxKernel.K.«adults».arr g.household.raw).getD k Lean.Json.null
  TaxKernel.K.«hiredBefore65».bool rawA || TaxKernel.K.«hiredBefore65».bool g.household.raw || TaxKernel.K.«hiredBefore65».bool g.raw

def isWorkplaceHealth (g : CanonGlobal) (a : Adult) (k : Nat) : Bool :=
  let isOecd := g.household.str? "krConvention" == some "oecd"
  let hasMp := TaxKernel.K.«krMonthlyPay».int g.raw > 0 || TaxKernel.K.«krMonthlyPay».int g.household.raw > 0
  a.wages > 0 && (isOecd || !KrTax.isPartTimeUnder60 (g.year : Int) a.wages (adultMonthlyHours g k) hasMp)

/-- 고용노동부고시 제2025-91호 (2026): "사업종류별 요율: 평균 1.41%" (law/moel_notice_2025-91_iac_rates_2026.html). -/
def iacIndustryAvgBp2026 : Int := 141
/-- 고용노동부고시 제2025-91호 (2026): "출퇴근재해 요율(전 업종 동일): 0.06%". -/
def iacCommuteBp2026 : Int := 6

/-- 산재보험료율 (basis points): 고용보험 및 산업재해보상보험의 보험료징수 등에 관한 법률 §§13①2·13⑤, 14③·14⑦
    (held `owners/KR/sources/ei_iac_collection_act_285369.html.gz`, lsiSeq=285369, sha256 `fdf19682...`).
    고용노동부고시 제2024-77호 (2025, admRulSeq=2100000251996, sha256 `87c35ade...`) & 제2025-91호 (2026, admRulSeq=2100000271450, sha256 `f59311da...`):
    사업종류별 평균 1.41 % (`141` bp, overridable via `krIacIndustryRateBp`) + 출퇴근재해 전 업종 0.06 % (`6` bp) = 1.47 % (`147` bp). -/

def iacRateBp (g : CanonGlobal) : Int :=
  let ov := TaxKernel.K.«krIacIndustryRateBp».int g.raw
  let ovH := TaxKernel.K.«krIacIndustryRateBp».int g.household.raw
  let ind := if ov > 0 then ov else if ovH > 0 then ovH else iacIndustryAvgBp2026
  ind + iacCommuteBp2026

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      let isOecd := g.household.str? "krConvention" == some "oecd"
      let iacBp := iacRateBp g
      ((g.household.adults.zipIdx.filter fun (a, k) => isWorkplaceHealth g a k).map fun (a, k) =>
        charge .sscEmployer "건강보험 (employer 3.545 %)" a.wages pos healthEmployer2025 (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "국민건강보험법 §§69⑥, 76①; 시행령 §§9①, 32, 44① (7.09 %, 60시간 미만 제외); 보건복지부고시 제2024-289호 제2조 제1호 (상한 9,008,340원/월)"))
      ++ ((g.household.adults.zipIdx.filter fun (a, k) => isWorkplaceHealth g a k).map fun (a, k) =>
        charge .sscEmployer "장기요양보험 (employer 0.4591 %)" a.wages pos ltcEmployer2025 (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "노인장기요양보험법 §9①, 시행령 §4 (건강보험료 × 0.9182 % / 7.09 %); 국민건강보험법 §69⑥ 상한·시행령 §9①"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        if !isOecd && KrTax.eiExempt65 (g.year : Int) a.age (adultHiredBefore65 g k) then
          charge .sscEmployer "고용보험 고용안정·직업능력개발사업 (employer 0.25 %)" a.wages pos (fun b => divR .down (25 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "고용보험법 §10② (65세 이후 고용 실업급여 면제); 고용보험료징수법 시행령 §12①1가 (0.25 %)")
        else
          charge .sscEmployer "고용보험 (employer 1.15 %)" a.wages pos (fun b => divR .down (115 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "고용보험료징수법 art. 14 (0.9 % + 0.25 %)"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "산재보험 (employer 1.47 % average: 1.41 % + 0.06 % commuting)" a.wages pos (fun b => divR .down (iacBp * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "고용보험 및 산업재해보상보험의 보험료징수 등에 관한 법률 §§13①2, 13⑤, 14③, 14⑦; 고용노동부고시 제2024-77호 (2025 사업종류별 평균 1.41 % + 출퇴근재해 전 업종 0.06 %)")) }

/-- 지방세법 art. 84-3 (1), 84-4: 0.5 % of the payroll when the monthly average exceeds 1.8억 (threshold, not allowance). -/
def jumin (bill : Int) : Int := if bill ≤ 12 * 180000000 then 0 else divR .down (50 * bill) BP
def juminF : Family :=
  { name := "3000 주민세 종업원분", covers := [.payroll],
    run := fun _ g _ => if g.entity != .company then [] else
      [charge .payroll "주민세 종업원분 (0.5 %)" g.company.payroll id jumin (level := .local) (statute := "지방세법 arts. 84-3 (1), 84-4")] }
/-- 국민연금 employer 4.5 %: wages spread evenly over 2025; monthly cap 6,170,000 to June, 6,370,000 from July 2025. -/
def npBase (w : Int) : Int := min (pos w / 2) 37020000 + min (pos w - pos w / 2) 38220000
/-- NPA arts.8(1),(2),88(3), version20584; EnforcementDecree5: workplace employer
and employee each45permille of monthly standard earnings. Under18 workplace
employees are enrolled unless they opt out; ordinary membership ends at60.
MOHW2024-6 /2025-24 floors390000/400000 and ceilings6170000/6370000, six months each:
https://www.law.go.kr/LSW/admRulLsInfoR.do?admRulSeq=2100000235432
https://www.law.go.kr/LSW/admRulLsInfoR.do?admRulSeq=2100000254486
https://www.law.go.kr/법령/국민연금법/(20584,20241220)/제88조
Use the unchanged core base arithmetic; max18 accounts for workplace enrolment
under art8(2), which differs from the core's under18 household convention. -/
def employerPension2025 (age : Nat) (wages : Int) : Int :=
  KrTax.pensionEmployee (max 18 age) wages 2025

def npF : Family :=
  { name := "2200 국민연금 (employer)", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then
      if g.year != 2025 || g.company.employees == 0 || g.company.payroll ≤ 0 then [] else
      let n : Int := Int.ofNat g.company.employees
      [flatCharge .sscEmployer "국민연금 (employer 4.5 %; 2025 monthly standard earnings)"
        (n * employerPension2025 40 (g.company.payroll / n)) (event := "payroll") (level := .social)
        (statute := "NPA8/88(3), EnforcementDecree5; MOHW2024-6/2025-24: monthly floors390000/400000, ceilings6170000/6370000; equally paid eligible employees")]
    else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "국민연금 (employer 4.5 %; cap 6.17 m a month to June, 6.37 m from July 2025)" a.wages id
          (fun w => if g.year == 2025 then employerPension2025 a.age w else divR .down (450 * npBase w) BP)
          (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
          (statute := if g.year == 2025 then "NPA8(1),(2),88(3); EnforcementDecree5; MOHW2024-6/2025-24: agebelow60, monthly1000won truncation, floor390000/400000 and ceiling6170000/6370000" else "국민연금법 art. 88 (9 %, half); 기준소득월액 상한 6,170,000 (2024-07 to 2025-06), 6,370,000 (2025-07 to 2026-06)") }

def families : List Family := [fam0, npF, juminF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => a.wages > 0) then [if g.year == 2025 then "산재보험 uses MOEL overall average 1.41 % + 0.06 % commuting (industry rate via krIacIndustryRateBp; merit rating §15② not modelled); pension uses steady annual wages as monthly standard earnings, statutory floors and1000won base truncation; under18 workplace membership presumed, opt-outs and voluntary continuing contributions not represented" else "산재보험 uses MOEL overall average 1.41 % + 0.06 % commuting (industry rate via krIacIndustryRateBp; merit rating §15② not modelled); lower pension income floor not modelled"] else [])

  ++ (if g.year == 2025 && g.entity == .company && g.company.payroll > 0 then ["company pension: equal full-year employee earnings, all ordinarily insured aged18-59; health, care, employment and accident contributions on company payroll remain uncomputed; zero headcount is not expressible"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jumin 2000000000 == 0
#guard jumin 3000000000 == 15000000
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 50000000 }] } } []).map (·.due) == [1772500, 229550, 575000, 735000]
#guard (npF.run [] { id := "t", household := { id := "t", adults := [{ wages := 50000000 }] } } []).map (·.due) == [2249640]
#guard (npF.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000000 }] } } []).map (·.due) == [3385800]
#guard npBase 80000000 == 75240000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employerPension2025 60 50000000 == 0
#guard employerPension2025 40 1200000 == 213300
#guard employerPension2025 17 1200000 == 213300
#guard healthEmployer2025 3000000000 == 54050040
#guard ltcEmployer2025 3000000000 == 6999823

end KrGlobal.Social
