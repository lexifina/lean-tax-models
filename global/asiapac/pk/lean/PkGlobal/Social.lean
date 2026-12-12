import PkGlobal.Pit

/-!
# Pakistan 2025: employer EOBI contribution (2200)
(B.) Employees' Old-Age Benefits Act 1976 s. 9: employer 5 % of the minimum wage (Rs 37,000 a month from 2025-07): Rs 1,850 a
month, Rs 22,200 a year per employee. Punjab Employees' Social Security (6 %) not modelled (C).
-/

namespace PkGlobal.Social
open TaxKernel TaxKernel.Global

/-- Employees' Old-Age Benefits Act1976 ss1(4),2(p),9(1),47,
including Finance Act2008 s9: employer5% of the statutory wage base.
Held legislation: global/gitlaw/git/pakistan-law.git,
acts/1976/employees-old-age-benefits-act/sections1,2,9,47.
Official institution: http://www.eobi.gov.pk/ (current5% statement);
http://www.eobi.gov.pk/rules/eobilaw.html is an older2005 consolidation.
The caller supplies the final2025monthly statutory base and insured/exempt
status. No nominal2025minimum-wage amount is asserted by this profile. -/
def declaredAssessment2025 (g : CanonGlobal) : List Charge :=
  let monthly := (g.raw.getObjValAs? Int "pkEobiAssessmentMonthlyBase").toOption.getD 0
  let covered := (g.raw.getObjValAs? Bool "pkEobiCovered").toOption.getD false
  let exempt := (g.raw.getObjValAs? Bool "pkEobiExempt").toOption.getD false
  let annual := if covered && !exempt then divR .down (12 * pos monthly * 500) BP else 0
  let st := "EOBIAct1976ss1(4),2(p),9(1),47;FinanceAct2008s9:5% of declaredstatutorymonthlywagebase for12months. Finalcoverageandpensioner/age/serviceexemption supplied;2025nominalminimumnotinferred."
  if g.entity == .company then
    if g.company.employees == 0 then [] else
    [charge .sscEmployer "EOBI (declared statutory wage base)" g.company.payroll id
      (fun _ => (g.company.employees : Int) * annual) (event := "payroll")
      (level := .social) (bearer := .entity) (statute := st)]
  else
    (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
      charge .sscEmployer "EOBI (declared statutory wage base)" a.wages id
        (fun _ => annual) (event := s!"adult {i+1}") (level := .social)
        (bearer := .employer) (statute := st)

def eobiF : Family :=
  { name := "2200 EOBI (employer)", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.year == 2025 && ((g.raw.getObjValAs? Int "pkEobiAssessmentMonthlyBase").toOption.getD 0) > 0 then
        declaredAssessment2025 g
      else if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
        charge .sscEmployer "EOBI (5 % of the minimum wage)" a.wages id (fun _ => 22200) (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := "EOBI Act 1976 s. 9 (minimum wage Rs 37,000)") }

def families : List Family := [eobiF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.year == 2025 && ((g.raw.getObjValAs? Int "pkEobiAssessmentMonthlyBase").toOption.getD 0) > 0 then
    ["EOBI assessment requires final statutory monthly wage base and explicit covered status; final exemption includes s9 pension/age rules and s47 exclusions. Uniform status and base for12months/allworkers; partial years and changes notcomputed. The legacy default22200 amount is not independently revalidated by this profile."]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (eobiF.run [] { id := "t", household := { id := "t", adults := [{ wages := 1000000 }] } } []).map (·.due) == [22200]

end PkGlobal.Social
