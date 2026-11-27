import TaxKernel.Global
import R5Common

/-!
# Egypt 2025: employer social insurance contributions (2200)

Social Insurance and Pensions Law No. 148 of 2019, NOSI's copy (1.x), for employees of
private employers (art. 2 first, items 3-5):
* art. 19(1)(a): old age, disability and death, employer "(12٪) من أجر المؤمن عليهم" (the 1 % step every seven years
  first applies after 2025);
* art. 36(2): end-of-service reward scheme, employer (1٪);
* art. 46(1)-(2): work injuries, employer (1٪) (treatment, paid over to the health insurance body) and (0.5٪) (cash
  benefits; up to 1 % by the Regulations' risk classes: the minimum is applied);
* art. 70(1)(a)(2): sickness, employer (3.25٪) for items 3-5;
* art. 86(1): unemployment, employer (1٪).
Total 18,75 % of the contribution wage, bounded by the Regulations' monthly limits, for 2025 EGP 2,300-14,500 (NOSI
notice of 30/11/2025 raising them from 1 January 2026; the 1.x model's source): the ceiling 174,000 a year is applied;
the floor is applied in the 2025 ordinary private employee profile below; companies require a known positive headcount.
-/

namespace EgGlobal
open TaxKernel TaxKernel.Global R5Common

def egCap : Int := 14500 * 12

/-- Law 148/2019 arts. 1(8), 19, 36, 46, 70, 86 and 115.
NOSI's 30 November 2025 notice states the prior monthly limits, EGP 2,300/14,500:
https://www.nosi.gov.eg/ar/News/Pages/2025-11-30.aspx
Held primary text
The profile is a private employee with ordinary Law 148 coverage, outside the
comprehensive health system, at the minimum injury cash rate. Annual wages mean
twelve equal contribution wages, with the January amount unchanged throughout.
The existing aggregate rate and whole-EGP annual rounding are retained. -/
def employerWage2025 (w : Int) : Int :=
  if w <= 0 then 0 else min egCap (max 27600 w)

/-- Law 148/2019 art. 70(1)(a)(2): sickness contribution 3.25 % applies to the full
contribution wage with no ceiling (art. 70 refers to "الأجر" without the monthly-limit
cap that art. 115 restricts to old-age/disability/death, end-of-service, injury and
unemployment).  The remaining 15.5 % (arts 19, 36, 46, 86) is bounded by egCap.
Total employer charge = 15.5 % × min(egCap, w) + 3.25 % × w. -/
def employerCharges2025 (g : CanonGlobal) : List Charge :=
  let name := "اشتراكات التأمين الاجتماعي (صاحب العمل)"
  let statute := "Law148/2019 arts1(8),19,36,46,70,86,115; NOSI notice2025-11-30: monthly contribution wage2300..14500; ordinary private coverage,15.5%capped+3.25%uncapped"
  if g.entity == .company then
    if g.company.payroll <= 0 || g.company.employees == 0 then [] else
    let n : Int := g.company.employees
    let wage := g.company.payroll / n
    [charge .sscEmployer name g.company.payroll
      (fun _ => n * employerWage2025 wage)
      (fun _ =>
        let capped := n * divR .down (1550 * employerWage2025 wage) BP
        let health := n * divR .down (325 * (pos wage)) BP
        capped + health)
      (level := .social) (bearer := .entity) (statute := statute)]
  else
    (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
      charge .sscEmployer name a.wages employerWage2025
        (fun b =>
          let capped := divR .down (1550 * b) BP
          let health := divR .down (325 * (pos a.wages)) BP
          capped + health)
        (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := statute)

def social : Family :=
  { name := "2200 social insurance (employer)", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.year == 2025 then employerCharges2025 g else
      employerOn "اشتراكات التأمين الاجتماعي (صاحب العمل)"
        "Law 148/2019 art. 19(1)(a) 12 %, 36(2) 1 %, 46 1 % + 0.5 %, 70(1)(a)(2) 3.25 %, 86(1) 1 % (EGP 14,500 a month)" 1875 egCap g }

def socialUnsupported (g : CanonGlobal) : List String :=
  if g.year == 2025 then
    ["Ordinary private employee profile under Law148/2019, outside the comprehensive health system: twelve equal monthly contribution wages, January wage unchanged. Injury cash rate is0.5%; employer medical exemptions, government/temporary/age-specific categories and variable contribution periods require further facts. Companies require positive headcount and identical pay; unknown headcount produces no employer charge. Existing aggregate18.75% and whole-EGP annual rounding retained."]
  else if g.entity == .company || !(g.household.adults.any (·.wages > 0)) then [] else
  ["employer social insurance: contribution-wage floor not applied; injury cash rate at the 0.5 % minimum; government employers (items 1-2) not distinguished"]

#guard egCap == 174000

end EgGlobal
