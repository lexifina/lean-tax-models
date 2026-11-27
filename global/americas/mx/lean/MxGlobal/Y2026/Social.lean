import MxGlobal.Social

/-!
# Mexico 2026: employer IMSS quotas (2200) (errata H3 mx 15)

LSS arts. 25, 28, 73, 106-107, 147, 211-212 not reformed in 2025-26 (LSS consolidation, copy of 25.2.2026: last reform
DOF 15-01-2026 touches arts. 2, 3, 111 A, 202, 286 J, 303 only): the 2025 rates. The quotas are set in
UMA: 117.31 pesos a day from 1.2.2026 (INEGI, Ley para Determinar el Valor de la UMA arts. 4-5), January 2026 at the
2025 value 113.14. The year is 31 days at 113.14 and 334 days at 117.31 (the 2025 model took 365 days at one UMA), the
wage spread evenly over the year; the25UMA cap (art.28) and three-UMA threshold apply separately
to January and February-December daily bases (arts.29/106).
-/

namespace MxGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon MxGlobal MxGlobal.Social

/-- UMA-days of 2026, centavos: 31 days at 113.14 + 334 days at 117.31. -/
def umaYear26 : Int := 31 * 11314 + 334 * 11731

def sbc26 (w : Int) : Int := min (pos w * 100) (25 * umaYear26)

/-- LSS arts.28-29 and106: daily base, cap and excess threshold in each month.
INEGI release1/25 (9Jan2025): "a partir del 1 de febrero de 2025", diario113.14;
release1/26 (8Jan2026): "a partir del 1 de febrero de 2026", diario117.31.
Official held sources, hashes and scope
The annual uniform wage and final whole-peso floor retain the existing scope. -/
def employerImssRate26 (w rate : Int) : Int :=
  if w ≤ 0 then 0 else
  let period (days u : Int) : Int :=
    let base := min (pos w * 100) (25 * u * 365)
    let excess := pos (base - 3 * u * 365)
    days * (2040000 * u * 365 + 110000 * excess + rate * base)
  divR .down (period 31 11314 + period 334 11731) (365 * 1000000000)

def employerImss26 (w : Int) : Int := employerImssRate26 w rateSbc

/-- LSS art73 in the official consolidation to DOF15Jan2026: declared initial class1-5;
the independently read INEGI2026 UMA-days remain unchanged. -/
def employerImssFor26 (g : CanonGlobal) (w : Int) : Int :=
  employerImssRate26 w (rateSbc - 54355 + initialRiskRate g)

def st26 : String := "LSS arts. 25, 73, 106 (transitorio 19o: 20.40 % of UMA + 1.10 % above 3 UMA), 107, 147, 211; 2026: articles not reformed (LSS consolidation to DOF 15-01-2026), UMA 113.14 to 31.1.2026 and 117.31 from 1.2.2026 (INEGI)"

def runImss26 (g : CanonGlobal) : List Charge :=
      if g.entity == .company then
        let actual := companyImssOnInsuredDays g 31504 11314 11731
        [charge .sscEmployer "IMSS cuotas patronales" g.company.payroll id
          (fun _ => actual.getD (payrollAmount (employerImssFor26 g) g.company))
          (event := "payroll") (level := .social) (bearer := .entity)
          (statute := st26 ++ (if actual.isSome then "; arts. 28, 29, 37: declared days subject to employer quotas" else ""))]
      else
        (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
          charge .sscEmployer "IMSS cuotas patronales" a.wages id (employerImssFor26 g) (event := s!"adult {i + 1}") (level := .social)
            (bearer := .employer) (statute := st26)

def sscF26 : Family := { sscF with run := fun _ g _ => runImss26 g }

def unsupported26 (g : CanonGlobal) : List String :=
  let actual := companyImssOnInsuredDays g 31504 11314 11731
  (if g.household.adults.any (·.wages > 0) || g.entity == .company then
    ["IMSS employer quotas 2026: mxInitialRiskClass1-5 declares first registration or activity change under LSS73; absent facts retain the classI reference0.54355%, subsequent experience assessment under LSS74 not computed; " ++
      (if actual.isSome then "declared insured days and integrated daily SBC" else "31 days at the 2025 UMA and 334 at the 2026 UMA, the wage spread evenly") ++
      "; employer payment of quota at the minimum wage not modelled"] else [])
  ++ companyImssCoverageNotes g actual

-- 200,000 a year: 20.40 % x 42,688.88 UMA-pesos + 1.10 % x (200,000 - 128,066.64) + 5.04355 % x 200,000 = 19,586 (2025: 19,324);
-- 2,000,000 is capped at 25 UMA a day: 72,865 (2025: 70,245)
#guard [100000, 200000, 2000000].map employerImss26 == [13752, 19586, 72865]
#guard [100000, 200000, 2000000].map employerImss == [13439, 19324, 70245]
#guard umaYear26 == 4268888 && employerImss26 0 == 0

end MxGlobal.Y2026.Social
