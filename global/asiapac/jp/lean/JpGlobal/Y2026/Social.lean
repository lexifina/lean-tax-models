import JpGlobal.Social
import JpGlobal.Y2026.RetainedSocial

/-! # Japan 2026: employer social insurance (2200)

Research jp.json entry 13 (B: MHLW FY2026 employment-insurance notice and the 協会けんぽ FY2026 pages, 告示 not read) and
errata 2026-11-22: 協会けんぽ Tokyo 9.91 % to February 2026, 9.85 % from March (employer half 4.955 % / 4.925 %); 介護
1.59 % to February, 1.62 % from March (half 0.795 % / 0.81 %, insured aged 40-64); 子ども・子育て支援金 0.23 % from April
(half 0.115 %); 雇用保険 employer 9/1000 to March 2026, 8.5/1000 from April. Wages spread evenly over the year, as in 2025
(health 2/12 + 10/12; 支援金 9/12; employment 3/12 + 9/12). 厚生年金 (18.3 %) and 子ども・子育て拠出金 (0.36 %) for FY2026 were
not read: those charges are dropped and listed grade C. Builder 3. -/

namespace JpGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def adults (g : CanonGlobal) : List (Adult × Nat) :=
  g.household.adults.zipIdx.filter fun (a, k) => a.wages > 0 && RetainedSocial.coverOf g k > 0

/-- Employment insurance covers 20 hours a week and more (雇用保険法 6条 1号), without the health and pension firm-size test. -/
def koyoAdults (g : CanonGlobal) : List (Adult × Nat) :=
  g.household.adults.zipIdx.filter fun (a, k) => a.wages > 0 && RetainedSocial.koyoOf g k

def retainedContributions (_ : List String) (g : CanonGlobal) (_ : List Charge) : List Charge :=
  RetainedSocial.charges g

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun a0 g p0 => retainedContributions a0 g p0 ++ (if g.entity == .company then [] else
      -- 健康保険法40,156,161: medical and care use the statutory standard remuneration grade.
      ((adults g).map fun (a, k) =>
        charge .sscEmployer "健康保険料 (協会けんぽ Tokyo, employer 4.955 % Jan-Feb, 4.925 % from Mar 2026)" a.wages (fun w => (RetainedSocial.coverOf g k : Int) * JpTax.kenpoStd w) (fun b => divR .down (59160 * b) 1200000) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "健康保険法 arts. 40, 160, 161; 協会けんぽ 東京 令和8年度 9.85 % from March 2026 dues (research jp.json entry 13, B)"))
      ++ (((adults g).filter fun (a, _) => decide (40 ≤ a.age ∧ a.age ≤ 64)).map fun (a, k) =>
        charge .sscEmployer "介護保険料 (employer 0.795 % Jan-Feb, 0.81 % from Mar 2026)" a.wages (fun w => (RetainedSocial.coverOf g k : Int) * JpTax.kenpoStd w) (fun b => divR .down (9690 * b) 1200000) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "健康保険法 arts. 40, 156, 160, 161; 介護保険法9(2); 協会けんぽ 令和8年度 1.62 % from March 2026 dues (errata 2026-11-22, A)"))
      ++ ((adults g).map fun (a, k) =>
        -- 健康保険法40,156(1),160条の2,161(1): Apr–Dec support uses the same standard remuneration as medical premiums.
        charge .sscEmployer "子ども・子育て支援金 (employer 0.115 % from Apr 2026)" a.wages (fun w => (RetainedSocial.coverOf g k : Int) * JpTax.kenpoStd w) (fun b => divR .down (1035 * b) 1200000) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "健康保険法40,156(1),160条の2,161(1); 協会けんぽ東京 令和8年度: standard monthly remuneration, 0.23% shared from April"))
      -- model review, 2 Dec 2026 (CALC-JP-2): 雇用保険法 第4条第1項, 第6条; 徴収法 第12条, 第31条: a worker of 20 hours or more who
      -- is no student is insured unless an exclusion is stated, and the employer owes its share whenever the worker
      -- owes his: a missing jpEmploymentInsuranceStatus is read as insured on both sides (the employee side since
      -- BL-JP-1); only "excluded" switches both off.
      ++ (((koyoAdults g).filter fun (_, k) => !(JpGlobal.Social.ordinaryEmploymentExcluded g k && !a0.contains "--oecd")).map fun (a, k) =>
        -- Both-year source words, versions and conditions: owners/JP/LAW_EMPLOYMENT_SECTORS.md.
        let numerator := RetainedSocial.employmentNumerator (employerOf g k)
        charge .sscEmployer
          (if numerator == 1035 then "雇用保険料 (employer 0.9 % Jan-Mar, 0.85 % from Apr 2026)"
            else "雇用保険料 (employer, 2026 statutory business category)")
          a.wages pos (fun b => divR .down (numerator * b) 120000)
          (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
          (statute := if numerator == 1035 then "労働保険徴収法 art. 12; FY2026 一般の事業 employer 8.5/1000 (MHLW notice; research jp.json entry 13, B)"
            else "労働保険徴収法12/31; MHLW FY2025 LL070207保01 and FY2026 LL080312保01: Jan-Mar2026 employer10/11 and Apr-Dec2026 employer9.5/10.5 per1000 by statutory agriculture/forestry/fishery/sake or construction category; regular insured payroll evenly paid"))) }

def unsupported (g : CanonGlobal) : List String := RetainedSocial.unsupported g

def hh (age : Nat) (w : Int) : CanonGlobal := { id := "h", household := { id := "h", adults := [{ age := age, wages := w }] } }
/- model review, 2 Dec 2026 (CALC-JP-2): the helper hh states no insured status and full-time hours, so the worker is read
as insured (雇用保険法 第4条第1項, 第6条) and the employer's 雇用 share (51 750, the figure this comment already gave) is
the last amount of both guards; before, the guards pinned it as uncomputed.
6 m, age 45: health 6 m x 59.16 / 1200 = 295 800 (2025: 297 650); 介護 48 450; 支援金 5 175; 雇用 51 750. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((fam0.run [] (hh 45 6000000) []).map (·.due)) == [549000, 21600, 295800, 48450, 5175, 51750]
#guard ((fam0.run [] (hh 30 6000000) []).map (·.due)) == [549000, 21600, 295800, 5175, 51750]
#guard (((JpGlobal.Social.fam0.run [] (hh 30 6000000) []).map (·.due)).take 2) == [549000, 297650]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((fam0.run [] { id := "company-check", year := 2026, entity := .company, household := { id := "company-check" }, company := { payroll := 1000000 } } []).map (·.due)) == [8625]

end JpGlobal.Y2026.Social
