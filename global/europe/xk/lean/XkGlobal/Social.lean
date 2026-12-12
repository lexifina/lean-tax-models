import XkGlobal.Pit
import TaxKernel.WellFormed

/-!
# XK 2025: Social family not reached (grade C)

* 2200 Employer social contributions and payroll taxes (Ligji për skemat pensionale (kontributi i punëdhënësit 5 %)): tried not read in the P4 pass (no dated employer rates with quotes in the 1.x model or fetched texts); would unlock: the act's 2025 employer rates and ceilings (official consolidation or the 1.x model's parameters with quotes)


## 2200 Kontributet pensionale të punëdhënësit (5 %) (gap pass, grade A)
Source: Gazeta Zyrtare e Republikës së Kosovës; read from lexifina/kosovo-law `ligje/04-l-101/neni-006.md` (commit 4ec6ba550c, in force 30.3.2012).
* neni 6.2: the employer pays 5 % of gross wages and the employee 5 %; no ceiling
* health insurance is not modelled: implementation of 04/L-249 was not verified, and 10/L-028 replaces it in 2026 with a separate approval and introductory phase
* Hand check: wages 12 000 EUR: 600
-/

namespace XkGlobal.Social
open TaxKernel TaxKernel.Global

def gxc0 : Contribution := { name := "Kontributi pensional i punëdhënësit", sched := Schedule.flat 500 }

-- provenance: property (well-formedness of the parameter record)
theorem gxc0_valid : TaxKernel.Contribution.wf gxc0 = true := by decide

def gxContribs : List (Contribution × Oecd × String) :=
  [(gxc0, .sscEmployer, "Ligji nr. 04/L-101 për fondet pensionale neni 6.2: punëdhënësi 5 % (punëmarrësi 5 %)")]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def gxHouseholdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages && XkTax.mayHavePreretirementWages a.age)).flatMap fun (a, i) =>
    gxContribs.map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On the company's gross payroll subject to the flat employer pension contribution. -/
def gxCompanyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  gxContribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id c.amount (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200 employer contributions (gap pass)", covers := [.sscEmployer],
     run := fun args g prev =>
       gxHouseholdCharges g ++ gxCompanyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["XK 2200 gap pass: Kontributet pensionale të punëdhënësit (5 %) (A, law as enacted, in force 30.3.2012, no amendment of neni 6 in the repository by 2025 (via lexifina/kosovo-law))"]

def healthInsuranceNotes (g : CanonGlobal) : List String :=
  let hasPayroll := if g.entity == .company then g.company.payroll > 0 else g.household.adults.any (·.wages > 0)
  if !hasPayroll then []
  else if g.year == 2026 then
    ["2200 XK: payroll health insurance not computed; Law 10/L-028 replaced 04/L-249 on 30 May 2026. Collection and applicable rates before and after the transition were not verified (10/L-028 arts. 21–22, 35–37)"]
  else
    ["2200 XK: payroll health insurance not computed; AI 07/2016 scheduled collection under Law 04/L-249, but actual commencement and the applicable rate were not verified (art. 37)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  healthInsuranceNotes g
  ++ (if g.entity == .company && g.company.payroll > 0 then ["2200: company payroll treated as gross wages subject to the employer pension contribution; retirement-age and full-time minimum-wage adjustments require employee payroll detail"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gxc0.amount 12000 == 600
#guard gxc0.amount 100000 == 5000

end XkGlobal.Social
