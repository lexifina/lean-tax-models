import KgGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Kyrgyzstan 2025: employer insurance contributions (2200)

(B.) The existing ordinary employer tariff and base remain subject to the recorded scope limits.
Tariffs Law art. 11(3): "От начисления и уплаты страховых взносов в полном объеме освобождаются все виды выплат,
начисленных в пользу работников подростков до 16 лет, принятых на работу в соответствии с Трудовым кодексом
Кыргызской Республики." Both 2025/2026: owners/KG/sources/cycle4_sources.json. The exemption uses the adult's
employmentUnderLabourCode fact; missing qualification is uncomputed. Wages must belong to the stated age period.
-/

namespace KgGlobal.Social
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (a, k) =>
        if a.age < 16 then
          let adult := (TaxKernel.K.«adults».arr g.household.raw)[k]?.getD Lean.Json.null
          if TaxKernel.K.«employmentUnderLabourCode».bool adult then
            [charge .sscEmployer "Страховые взносы работодателя (освобождение до 16 лет)" a.wages pos (fun _ => 0)
              (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
              (statute := "Tariffs Law art. 11(3): payments to employees under 16 hired under the Labour Code are exempt")]
          else []
        else
          -- 2 Dec 2026. Tariffs Law (No. 8 of 24 January 2004) art.
          -- 2-2(1)(а), inserted by Law No. 136 of 23 July 2024 art. 7 (held owners/KG/sources/tariffs_current_article2_2.txt,
          -- EMPLOYER_SCOPE.md): «Для работодателей (за исключением, указанных в пункте 3 настоящей статьи) ... в размере
          -- 2,25 процента». Art. 2-2 is the rule for businesses and non-profit organisations; the 17.25 % of art. 2 stays
          -- for the classes of art. 2-2(3) (budget-financed bodies, nationally significant mining, electricity/heat/gas
          -- supply, alcohol, tobacco and fuel, cellular and internet operators, banks and credit institutions), stated by
          -- the adult's `kgEmployerArticle2: true`. The art. 13(3) minimum base (100 % of the district average wage) is not
          -- applied: the district and the wage series are not in the inputs.
          let adult := (TaxKernel.K.«adults».arr g.household.raw)[k]?.getD Lean.Json.null
          -- Law No. 8 of 24 Jan 2004 art. 13(4) (inserted by Law No. 243 of 29 Oct 2025 art. 11(9)(б), in force 1 Jan 2026 by art. 17):
          -- combined monthly SSC base capped at 20x prior-year republic average monthly wage (240x annual).
          -- Official 2026 STI schedule (KG_STI_annual_base_2026_adj21.pdf): "Кыргызская Республика: 36 047" KGS/month (240 * 36047 = 8,651,280 KGS/yr).
          let repCap := match g.household.raw.getObjValAs? Int "kgRepublicAvgMonthlyWage" with
            | .ok r => if r > 0 then 240 * r else 0
            | .error _ => if g.year ≥ 2026 || g.household.year ≥ 2026 then 240 * 36047 else 0
          let capBase (b : Int) : Int := if repCap > 0 then min b repCap else b
          if TaxKernel.K.«kgEmployerArticle2».bool adult then
            [charge .sscEmployer "Страховые взносы (employer 17.25 %)" a.wages (fun w => capBase (pos w)) (fun b => divR .down (1725 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Law on Tariffs of Insurance Contributions art. 2(1)(а), art. 13(4)")]
          else
            -- 2 Dec 2026: art. 13(3)(б): the employer contribution of art.
            -- 2-2(1) «не может быть меньше суммы, исчисленной от 100 процентов среднемесячной заработной платы». The average
            -- monthly wage of the district and year that applies to the employer is stated by the household key
            -- `avgMonthlyWage`, the same key the income-tax minimum base of Tax Code art. 187(2) reads.
            let avg := match g.household.raw.getObjValAs? Int "avgMonthlyWage" with
              | .ok x => if x > 0 then 12 * x else 0
              | .error _ => 0
            [charge .sscEmployer "Страховые взносы (employer 2.25 %)" a.wages (fun w => if w > 0 then capBase (max w avg) else 0) (fun b => divR .down (225 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Law on Tariffs of Insurance Contributions art. 2-2(1)(а), art. 13(4)")]) }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  let uncomputed := KgTax.uncomputedEmployeeAdults g.household
  (if g.companyOnly then [] else uncomputed.map fun k =>
    s!"2100 employee contributions on adult {k + 1}: not computed: Tariffs Law art. 11(3) requires hiring under the Labour Code; adult employmentUnderLabourCode was not stated") ++
  (if g.entity == .company then [] else uncomputed.map fun k =>
    s!"2200 employer contributions on adult {k + 1}: not computed: Tariffs Law art. 11(3) requires hiring under the Labour Code; adult employmentUnderLabourCode was not stated")

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due) == [2250] -- art. 2-2(1)(а): 2.25 % for an employer outside art. 2-2(3) (was 17250; 2 Dec 2026)
#guard (fam0.run [] { id := "t", year := 2025, household := { id := "t", year := 2025, adults := [{ wages := 10000000 }] } } []).map (·.due) == [225000]  -- 2025: no art. 13(4) cap
#guard (fam0.run [] { id := "t", year := 2026, household := { id := "t", year := 2026, adults := [{ wages := 10000000 }] } } []).map (·.due) == [194653]  -- 2026: art. 13(4) cap 240 * 36047 = 8651280

end KgGlobal.Social
