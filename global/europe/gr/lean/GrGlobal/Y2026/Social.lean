import GrGlobal.Social
import TaxKernel.WellFormed

/-!
# Greece 2026: employer contributions (2200/3000) (builder B2, reviewer R2 gr 9)

* Ceiling of insurable earnings (ν. 4387/2016 art. 38 par. 2): 7 761,94 EUR a month from 1.1.2026 (Δ.15/Δ΄/1865, ΦΕΚ Β'
  318/29.1.2026: "προσαυξάνεται κατά 2,5 %"; 2025: 7 572,62) (A); over 12 monthly instalments as in 2025: 93 143 EUR a year (12 x 7 761,94 = 93 143,28, floored).
* Employer total 21,79 % for ordinary private-sector employees unchanged: ν. 5355/2026 art. 21 (ΔΥΠΑ part) and secondary
  reports (B). The employee unemployment cut of ν. 5355/2026 starts 1.4.2027 (outside 2026).
-/

namespace GrGlobal.Y2026.Social
open TaxKernel TaxKernel.Global GrGlobal.Social

/-- 12 × 7 761,94 = 93 143,28, floored (2025: 90 871). -/
def ceil26 : Int := 93143
def c0_26 : Contribution := { c0 with ceiling := ceil26 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_26_valid : TaxKernel.Contribution.wf c0_26 = true := by decide

def contribs26 : List (Contribution × Oecd × String) :=
  contribs.map fun (c, o, st) => (c0_26, o, st ++ "; 2026: ceiling 7 761,94 EUR a month (Δ.15/Δ΄/1865, ΦΕΚ Β' 318/2026, A); 21,79 % unchanged per ν. 5355/2026 art. 21 (ΔΥΠΑ part) and secondary reports (B) (reviewer R2 gr 9)")

def householdCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, i) => 0 < a.wages || 0 < inKindCents g i)).flatMap fun (a, i) =>
    let ik := inKindCents g i
    let base := if ik ≤ 0 then a.wages else (pos a.wages * 100 + ik) / 100
    contribs26.map fun (c, o, st) =>
      charge o c.name base id (fun _ => amountWithInKind c a.wages ik) (event := s!"adult {i + 1}") (level := .social)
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
  (if g.household.adults.zipIdx.any (fun (a, i) => 0 < a.wages || 0 < inKindCents g i) then ["2200 GR 2026: the employer rate is the 21,79 % total for ordinary employees (heavy and unhealthy work +3,60 %, construction and other packages not modelled); the ceiling applied over 12 monthly instalments (ν. 4387/2016 art. 38 par. 2: monthly ceiling)"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

-- ceilings: 2025 90 871 (12 × 7 572,62), 2026 93 143 (12 × 7 761,94); line 50 guard checks equal at same wage
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0_26.amount 50000 == c0.amount 50000
#guard c0_26.amount 200000 == 20295
#guard c0_26.amount 93143 > c0_26.amount 92000
#guard c0_26.amount 93143 == 20295
#guard c0.amount 90871 > c0.amount 89000
#guard (contribs26.map (·.1.name)) == [c0.name]
#guard amountWithInKind c0_26 7471 9960 == 1649
#guard amountWithInKind c0_26 20389 228580 == 4940
#guard amountWithInKind c0_26 0 100000 == 217
#guard amountWithInKind c0_26 93100 50000 == c0_26.amount 200000

end GrGlobal.Y2026.Social
