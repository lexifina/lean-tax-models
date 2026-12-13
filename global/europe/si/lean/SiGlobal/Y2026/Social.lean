import SiGlobal.Social
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Slovenia 2026: employer contributions (2200/3000), builder 5, errata reviewer L2 si 16

ZDOsk-1 56. člen (1) (slovenia-law `zdosk-1/clen-056.md` at a31df4895): the employer "plačuje prispevek za obvezno
zavarovanje za DO po stopnji 1 odstotek" from 1. 7. 2025. The 2025 model charges 0,50 % of the year's pay (6 of 12
months); 2026 pay bears 1,00 % for the whole year (A). The other five employer rates: TEDB SSC employers situation
2026 identical to 2025 (B), as in the earlier 2026 filter.
-/

namespace SiGlobal.Y2026.Social
open TaxKernel TaxKernel.Global SiGlobal.Social

/-- Long-term care, employer, 2026: 1,00 % of the whole year's pay (ZDOsk-1 56. člen (1)); same name as 2025. -/
def c5_26 : Contribution := Contribution.withContribId ( { c5 with sched := Schedule.flat 100 }) ⟨"SiGlobal.Social.c5"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c5_26_valid : TaxKernel.Contribution.wf c5_26 = true := by decide

def ev26 : String := "; 2026: TEDB SSC employers situation 2026: rate section identical to 2025 (B)"

def contribs26 : List (Contribution × Oecd × String) :=
  contribs.map fun (c, o, st) =>
    if c.isContrib c5 then
      (c5_26, o, "ZDOsk-1 56. člen (1): 1 % from 1. 7. 2025; 2026: 1,00 % of the whole year's pay (slovenia-law zdosk-1/clen-056.md a31df4895; errata reviewer L2 si 16, A)")
    else (c, o, st ++ ev26)

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    let rawAdult := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null
    let eligible := olderEmployeeBase rawAdult a.age a.wages
    if useEmployeeMinimum rawAdult 2026 a.wages then
      minimumHouseholdCharges contribs26 rawAdult a.age 2026 a.wages i
    else contribs26.map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => olderEmployeeAmount c eligible x)
        (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st ++ (if c.isContrib c0 && eligible > 0 then "; ZPIZ-2 čl. 156: employer PIZ exemption 30 %" else ""))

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
  (if g.household.adults.any (fun a => 0 < a.wages) then ["employer minimum base defaults to full-time 12-month pay (prorate with siEmploymentShare, disable with siEmployeeMinimumAnnual=false); employee parental/unemployment shortfall is not modelled"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

-- the changed value: 1,00 % in 2026, 0,50 % (half the year) in the 2025 definition
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c5_26.amount 50000 == 500
#guard c5_26.amount 200000 == 2000
#guard c5.amount 50000 == 250
#guard c5.amount 200000 == 1000
-- same six contributions, same names; the other five unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (contribs26.map (·.1.name)) == (contribs.map (·.1.name))
#guard ((contribs26.filter (·.1.name != c5.name)).map (·.1.amount 100000)) == ((contribs.filter (·.1.name != c5.name)).map (·.1.amount 100000))

end SiGlobal.Y2026.Social
