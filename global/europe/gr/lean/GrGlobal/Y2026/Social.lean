import GrGlobal.Social

/-!
# Greece 2026: employer contributions (2200/3000)

* Ceiling of insurable earnings (ν. 4387/2016 art. 38 par. 2): 7 761,94 EUR a month from 1.1.2026 (Δ.15/Δ΄/1865, ΦΕΚ Β'
  318/29.1.2026: "προσαυξάνεται κατά 2,5 %"; 2025: 7 572,62) (A); over 14 instalments as in 2025: 108 667 EUR a year.
* Employer total 21,79 % for ordinary private-sector employees unchanged: ν. 5355/2026 art. 21 (ΔΥΠΑ part) and secondary
  reports (B). The employee unemployment cut of ν. 5355/2026 starts 1.4.2027 (outside 2026).
-/

namespace GrGlobal.Y2026.Social
open TaxKernel TaxKernel.Global GrGlobal.Social

/-- 14 × 7 761,94 = 108 667,16, whole euros down (2025: 106 016). -/
def ceil26 : Int := 108667
def c0_26 : Contribution := { c0 with ceiling := ceil26 }

def contribs26 : List (Contribution × Oecd × String) :=
  contribs.map fun (c, o, st) => (c0_26, o, st ++ "; 2026: ceiling 7 761,94 EUR a month (Δ.15/Δ΄/1865, ΦΕΚ Β' 318/2026); 21,79 % unchanged per ν. 5355/2026 art. 21 (ΔΥΠΑ part) and secondary reports (B)")

def householdCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    contribs26.map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs26.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges26 g ++ companyCharges26 g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then ["2200 GR 2026: the employer rate is the 21,79 % total for ordinary employees (heavy and unhealthy work +3,60 %, construction and other packages not modelled); the ceiling taken over 14 instalments"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

-- below both ceilings equal in both years; the ceiling moved: 108 667 in 2026, 106 016 in 2025, both sides in both years
#guard c0_26.amount 50000 == c0.amount 50000
#guard c0_26.amount 200000 == c0_26.amount 108667
#guard c0_26.amount 108667 > c0_26.amount 107000
#guard c0.amount 108667 == c0.amount 106016
#guard c0.amount 106016 > c0.amount 105000
#guard (contribs26.map (·.1.name)) == [c0.name]

end GrGlobal.Y2026.Social
