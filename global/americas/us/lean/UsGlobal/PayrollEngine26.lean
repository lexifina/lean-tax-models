import UsGlobal.Pit

/-!
# United States: 2026 state payroll contributions, parameter engine (nix plan, 30 Nov 2026)

`engineCharges table g` prices each state's payroll contributions on the household adults' wages, from one
`PayrollParams` record per state (schema `uscov/nonincome/payroll/SCHEMA.md`; records generated into
`UsGlobal/PayrollParams26.lean` by `payroll/gen.py`; a state is in the table only when its six worked cases match on
a kept build).

* The state of an adult's wages: the adult's `wageState`, else the household's `futaWageState`, else its `usState`.
* Each contribution: `rate x min(wages, wageBase)` (no base = all wages), at most `maxCents` a year, whole dollars half
  up; one employer per adult. Employee shares book under 2100 (borne by the household), employer shares under 2200
  (or 3000 for a payroll tax that confers no entitlement), borne by the employer, as federal FICA is.
* Employer unemployment insurance is charged at the statutory new-employer rate; the adult key `stateUiRatePct`
  (percent, e.g. 1.25) replaces it with the employer's assigned rate.
* A contribution with `minEmployees` is charged only when the adult's `employerEmployees` (when given) reaches it.
* `deferKeys`: when the household or the adult carries one of them, an existing keyed rule prices that state's
  payroll contributions and the engine charges nothing for that adult.
Self-employment income is not a wage here (elective coverage is not modelled).
-/

namespace UsGlobal.PayrollEngine26
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

/-- One contribution on an employee's wages. -/
structure Contrib26 where
  name : String
  program : String := "ui"
  employer : Bool := true
  /-- "2100" | "2200" | "3000"; "" = 2100 for the employee, 2200 for the employer -/
  oecd : String := ""
  /-- rate as a fraction of wages x 10^8 (1 % = 1000000) -/
  rateE8 : Int := 0
  /-- annual wages per employee subject to it (0 = all wages) -/
  wageBase : Int := 0
  /-- annual cap per employee, cents (0 = none) -/
  maxCents : Int := 0
  /-- charged only when the employer has at least this many employees (0 = always) -/
  minEmployees : Int := 0
  /-- adult key (percent) that replaces the rate, e.g. stateUiRatePct -/
  rateKey : String := ""
  cite : String := ""
  deriving Inhabited

structure PayrollParams where
  state : String
  stateName : String
  contribs : List Contrib26 := []
  deferKeys : List String := []
  cites : String := ""
  notModelled : List String := []
  deriving Inhabited

def hasKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- A percent given as a JSON number, as a fraction x 10^8 (2.7 -> 2700000), half up. -/
def pctE8? (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    some ((2 * n.mantissa * 1000000 + d) / (2 * d))
  | _ => none

/-- The state whose payroll laws cover an adult's wages. -/
def wageStateOf (h a : Json) : String :=
  let w := strField a "wageState"
  if w != "" then w else
  let f := strField h "futaWageState"
  if f != "" then f else strField h "usState"

def oecdOf (c : Contrib26) : Oecd :=
  if c.oecd == "3000" then .payroll
  else if c.oecd == "2100" then .sscEmployee
  else if c.oecd == "2200" then .sscEmployer
  else if c.employer then .sscEmployer else .sscEmployee

/-- (wages subject, rate used x 10^8, contribution in whole dollars half up). -/
def amountOf (c : Contrib26) (a : Json) (wages : Int) : Int × Int × Int :=
  let subject := if c.wageBase > 0 then min (pos wages) c.wageBase else pos wages
  let rate := pos (if c.rateKey != "" then (pctE8? a c.rateKey).getD c.rateE8 else c.rateE8)
  let e8 := subject * rate
  let e8 := if c.maxCents > 0 then min e8 (c.maxCents * 1000000) else e8
  (subject, rate, divR .halfUp e8 100000000)

def employerMeets (c : Contrib26) (a : Json) : Bool :=
  c.minEmployees <= 0 || !hasKey a "employerEmployees" || intField a "employerEmployees" >= c.minEmployees

def lookup (table : List (String × PayrollParams)) (st : String) : Option PayrollParams :=
  (table.find? (fun e => e.1 == st)).map (·.2)

def adultsOf (g : CanonGlobal) : List ((Adult × Json) × Nat) :=
  (g.household.adults.zip (arrField g.household.raw "adults").toList).zipIdx

def engineCharges (table : List (String × PayrollParams)) (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.year != 2026 then [] else
  let h := g.household.raw
  (adultsOf g).flatMap fun ((ad, j), i) =>
    if ad.wages <= 0 then [] else
    match lookup table (wageStateOf h j) with
    | none => []
    | some p =>
      if p.deferKeys.any (fun k => hasKey h k || hasKey j k) then [] else
      p.contribs.filterMap fun c =>
        if !employerMeets c j then none else
        let (subject, rate, amt) := amountOf c j ad.wages
        some (charge (oecdOf c) s!"{p.stateName} {c.name}" ad.wages (fun _ => subject) (fun _ => amt)
          (event := s!"adult {i+1}") (level := .state) (bearer := if c.employer then .employer else .entity)
          (statute := s!"{c.cite}; tax year 2026; parameter engine PayrollEngine26: {p.state} {if c.employer then "employer" else "employee"} share, wages {ad.wages}, subject {subject}, rate {rate} x 1e-8{if c.maxCents > 0 then s!", annual cap {c.maxCents} cents" else ""}"))

def engineNotes (table : List (String × PayrollParams)) (g : CanonGlobal) : List String :=
  if g.entity == .company || g.year != 2026 then [] else
  let h := g.household.raw
  let sts := ((adultsOf g).filterMap fun ((ad, j), _) =>
    if ad.wages <= 0 then none else
    match lookup table (wageStateOf h j) with
    | some p => if p.deferKeys.any (fun k => hasKey h k || hasKey j k) then none else some p
    | none => none)
  let uniq := sts.foldl (fun acc p => if acc.any (·.state == p.state) then acc else acc ++ [p]) []
  uniq.map fun p =>
    s!"2200 incomplete: {p.stateName} 2026 payroll contributions by the parameter engine (UsGlobal/PayrollEngine26.lean): employer unemployment insurance at the statutory new-employer rate unless the adult gives stateUiRatePct (the assigned rate, percent); one employer per adult, taken to meet every employer-size condition unless the adult gives employerEmployees; self-employment not covered" ++
      (if p.notModelled.isEmpty then "" else "; not modelled: " ++ "; ".intercalate p.notModelled)

end UsGlobal.PayrollEngine26
