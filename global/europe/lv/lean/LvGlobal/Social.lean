import LvGlobal.Pit

/-!
# LV 2025: employer social contributions (2200) and payroll taxes (3000)

Source: the dated statute quotes carried by the 1.x model's parameters (`lean/LvTax/Params.lean`, vendored, sha256 in VENDORED.sha256).
* LvTax.Params: VSAOI 18. panta 1. daļa "34,09 procenti, no kuriem 23,59 procentus maksā darba devējs un 10,50 procentus — darba ņēmējs"
* `maxObject`: "105 300 euro"
-/

namespace LvGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "VSAOI (darba devējs)", sched := Schedule.flat 2359, ceiling := 105300 }

def ordinaryStatute : String :=
  "VSAOI likums 18. pants 1. daļa: 23,59 % darba devējs; maksimālais objekts 105 300 euro"

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, ordinaryStatute)]

/-- `lvEmployerPensionClass` states the applicable awarded pension class for the wage period.
Pension income alone does not establish this class. -/
def householdRule (input : Lean.Json) : Contribution × String :=
  match strField input "lvEmployerPensionClass" with
  | "servicePension" | "stateSpecialDisabilityPension" =>
    ({ c0 with sched := Schedule.flat 2194 }, -- MK noteikumi Nr. 786, 4. punkts (2025, 2026): "attiecīgi 21,94 % un 9,76 %"
      "VSAOI likums 20. panta 3. daļas 2. punkts; MK noteikumi Nr. 786, 4. punkts")
  | "stateOldAgePension" =>
    ({ c0 with sched := Schedule.flat 2077 }, -- MK noteikumi Nr. 786, 3. punkts (2025, 2026): "attiecīgi 20,77 % un 9,25 %"
      "VSAOI likums 20. panta 3. daļas 1. punkts; MK noteikumi Nr. 786, 3. punkts")
  | _ => (c0, ordinaryStatute)

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let adultInputs := arrField g.household.raw "adults"
  (g.household.adults.zipIdx.filter (fun (adult, _) => 0 < adult.wages)).map fun (adult, index) =>
    let (contribution, statute) := householdRule (adultInputs[index]?.getD .null)
    charge .sscEmployer contribution.name adult.wages id contribution.amount
      (event := s!"adult {index + 1}") (level := .social) (bearer := .employer) (statute := statute)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["LV 2200/3000: VSAOI likums (2025 redaction, via the 1.x model)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 105300 < a.wages) then ["solidarity tax on wages above 105 300 euro (Solidaritātes nodokļa likums) not modelled"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

#guard c0.amount 50000 == 11795
#guard c0.amount 200000 == 24840

end LvGlobal.Social
