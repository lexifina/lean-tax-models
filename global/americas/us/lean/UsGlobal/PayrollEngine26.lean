import UsGlobal.UsState
import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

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

/-- The payroll program a contribution funds. L057 (reviewer D4 2026-12-12): was a String compared with literals; now a closed type, so a
misspelt table value no longer compiles. `name` is the former text. -/
inductive PayrollProgram where
  | ui | uiSurcharge | training | familyLeave | medicalLeave | disability | longTermCare | other
  deriving Repr, BEq, DecidableEq, Inhabited

def PayrollProgram.name : PayrollProgram → String
  | .ui => "ui"
  | .uiSurcharge => "ui_surcharge"
  | .training => "training"
  | .familyLeave => "family_leave"
  | .medicalLeave => "medical_leave"
  | .disability => "disability"
  | .longTermCare => "long_term_care"
  | .other => "other"

instance : ToString PayrollProgram := ⟨PayrollProgram.name⟩

/-- One contribution on an employee's wages. -/

structure Contrib26 where
  name : String
  program : PayrollProgram := .ui
  employer : Bool := true
  /-- the OECD heading (`none`: 2100 for the employee, 2200 for the employer); L057 D5: an `Oecd`, was its code as a
  String ("2100" / "2200" / "3000") -/
  oecd : Option Oecd := none
  /-- rate as a fraction of wages x 10^8 (1 % = 1000000) -/
  rateE8 : Int := 0
  /-- annual wages per employee subject to it (0 = all wages) -/
  wageBase : Int := 0
  /-- annual cap per employee, cents (0 = none) -/
  maxCents : Int := 0
  /-- charged only when the employer has at least this many employees (0 = always) -/
  minEmployees : Int := 0
  /-- adult key (percent) that replaces the rate, e.g. stateUiRatePct; L057 D5: a declared key, was its name -/
  rateKey : Option InputKey := none
  cite : String := ""
  deriving Inhabited

structure PayrollParams where
  /-- L057 D5: the jurisdiction (was its USPS code as a String) -/
  state : UsState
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
  let w := TaxKernel.K.«wageState».str a
  if w != "" then w else
  let f := TaxKernel.K.«futaWageState».str h
  if f != "" then f else TaxKernel.K.«usState».str h

def oecdOf (c : Contrib26) : Oecd :=
  if c.oecd == some Oecd.payroll then .payroll
  else if c.oecd == some Oecd.sscEmployee then .sscEmployee
  else if c.oecd == some Oecd.sscEmployer then .sscEmployer
  else if c.employer then .sscEmployer else .sscEmployee

/-- (wages subject, rate used x 10^8, contribution in whole dollars half up). -/
def amountOf (c : Contrib26) (a : Json) (wages : Int) : Int × Int × Int :=
  let subject := if c.wageBase > 0 then min (pos wages) c.wageBase else pos wages
  let rate := pos (match c.rateKey with | some k => (pctE8? a k.name).getD c.rateE8 | none => c.rateE8)
  let e8 := subject * rate
  let e8 := if c.maxCents > 0 then min e8 (c.maxCents * 1000000) else e8
  (subject, rate, divR .halfUp e8 100000000)

def employerMeets (c : Contrib26) (a : Json) : Bool :=
  c.minEmployees <= 0 || !TaxKernel.K.«employerEmployees».has a || TaxKernel.K.«employerEmployees».int a >= c.minEmployees

def lookup (table : List (String × PayrollParams)) (st : String) : Option PayrollParams :=
  (table.find? (fun e => e.1 == st)).map (·.2)

def adultsOf (g : CanonGlobal) : List ((Adult × Json) × Nat) :=
  (g.household.adults.zip (TaxKernel.K.«adults».arr g.household.raw).toList).zipIdx

def strListField (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.arr xs) => xs.toList.filterMap fun
      | .str s => some s.toUpper
      | _ => none
  | _ => []

def uiContribOf (table : List (String × PayrollParams)) (st : String) : Option (PayrollParams × Contrib26) :=
  match lookup table st.toUpper with
  | none => none
  | some p => (p.contribs.find? (fun c => c.program == .ui && c.employer)).map (fun c => (p, c))

def ctWhTax (w : Int) : Int :=
  let w := pos w
  let b1 := min w 10000
  let b2 := min (pos (w - 10000)) 40000
  let b3 := min (pos (w - 50000)) 50000
  let b4 := min (pos (w - 100000)) 100000
  let b5 := min (pos (w - 200000)) 50000
  let b6 := min (pos (w - 250000)) 250000
  let b7 := pos (w - 500000)
  divR .halfUp (b1 * 200 + b2 * 450 + b3 * 550 + b4 * 600 + b5 * 650 + b6 * 690 + b7 * 699) 10000

def vaWhTax (w : Int) : Int :=
  let w := pos w
  let b1 := min w 3000
  let b2 := min (pos (w - 3000)) 2000
  let b3 := min (pos (w - 5000)) 12000
  let b4 := pos (w - 17000)
  divR .halfUp (b1 * 200 + b2 * 300 + b3 * 500 + b4 * 575) 10000

/-- A rate schedule as the statute states it: rows `(over, base amount, rate in basis points)` in ascending order, the
first row `(0, 0, bp)`; tax = base of the last row whose `over` is below the income, plus the rate on the excess
(whole dollars, half up). -/
def stepTax (rows : List (Int × Int × Int)) (w : Int) : Int :=
  let w := pos w
  let r := rows.foldl (fun acc r => if r.1 < w then r else acc) (0, 0, 0)
  r.2.1 + divR .halfUp ((w - r.1) * r.2.2) 10000

/-- N.Y. Tax Law § 601(c)(1)(B): (vi) "beginning in two thousand twenty-three and before two thousand twenty-six"
("Not over $8,500 4% ... Over $25,000,000 $2,509,929 plus 10.90%") for 2025; (vii) "beginning after two thousand
twenty-five and before two thousand twenty-seven" ("Not over $8,500 3.90% ... Over $80,650 but not over $215,400
$4,191 plus 5.90% ... Over $25,000,000 $2,509,714 plus 10.90%") for 2026. -/
def nyRows (y : Nat) : List (Int × Int × Int) :=
  if y ≥ 2026 then [(0, 0, 390), (8500, 332, 440), (11700, 473, 515), (13900, 586, 540), (80650, 4191, 590),
    (215400, 12141, 685), (1077550, 71198, 965), (5000000, 449714, 1030), (25000000, 2509714, 1090)]
  else [(0, 0, 400), (8500, 340, 450), (11700, 484, 525), (13900, 600, 550), (80650, 4271, 600),
    (215400, 12356, 685), (1077550, 71413, 965), (5000000, 449929, 1030), (25000000, 2509929, 1090)]

def nyWhTax (w : Int) : Int := stepTax (nyRows 2026) w

/-- 35 ILCS 5/201(b)(5.4): 4.95 % of net income (taxable years beginning on or after July 1, 2017). -/
def ilWhTax (w : Int) : Int := divR .halfUp (pos w * 495) 10000

/-- A.R.S. § 43-1011(A)(9) (held text law/az_ars_43-1011-v2_azlaw_f1f157911c5f.md): "for taxable years beginning from
and after December 31 of the year in which notice is provided ... the tax is 2.5% of taxable income". -/
def azWhTax (w : Int) : Int := divR .halfUp (pos w * 250) 10000

/-- W. Va. Code § 11-21-4j(a) (taxable years beginning on and after January 1, 2026): 2.11 % to $10,000, 2.81 % to
$25,000, 3.16 % to $40,000, 4.22 % to $60,000, 4.58 % above. -/
def wvWhTax (w : Int) : Int :=
  let w := pos w
  let b1 := min w 10000
  let b2 := min (pos (w - 10000)) 15000
  let b3 := min (pos (w - 25000)) 15000
  let b4 := min (pos (w - 40000)) 20000
  let b5 := pos (w - 60000)
  divR .halfUp (b1 * 211 + b2 * 281 + b3 * 316 + b4 * 422 + b5 * 458) 10000

/-- 2026 interstate unemployment insurance (CWC, 4-tier localization, prior-state SUTA credit) and
nonresident employer wage-withholding safe-harbor / reciprocity / MSRRA rules.
Triggered only when the explicit interstate keys are present in `company` or `household` for tax year 2026. -/
def interstateCharges (table : List (String × PayrollParams)) (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let raw := if g.entity == .company then g.raw.getObjValD TaxKernel.K.«company».name else g.household.raw
  -- 1. 26 U.S.C. § 3304(a)(9)(A)-(B): Interstate Arrangement for Combining Employment and Wages (CWC)
  let cwc : List Charge :=
    if !TaxKernel.K.«statesWorked».has raw then [] else
    (strListField raw "statesWorked").filterMap fun st =>
      let w := pos (intField raw s!"wages{st}")
      if w <= 0 then none else
      match uiContribOf table st with
      | none => none
      | some (p, c) =>
        let (subject, rate, amt) := amountOf c raw w
        some (charge .sscEmployer s!"{p.stateName} interstate UI (CWC combined-wage)" w (fun _ => subject) (fun _ => amt)
          (level := .state) (bearer := .employer)
          (statute := s!"26 U.S.C. § 3304(a)(9)(A)-(B); 20 C.F.R. part 616 (2026): multi-state CWC UI wages in {st} {w}, subject {subject}, rate {rate} x 1e-8"))
  -- 2. Cal. Unemp. Ins. Code §§ 602-603; N.Y. Lab. Law § 511: four-tier UI localization cascade
  let loc : List Charge :=
    if !TaxKernel.K.«workStates».has raw then [] else
    let w := pos (TaxKernel.K.«wages».int raw)
    if w <= 0 then [] else
    let ws := strListField raw "workStates"
    let pick (k : String) : Option String :=
      let v := (strField raw k).toUpper
      if v != "" && (ws.isEmpty || ws.contains v) then some v else none
    let chosen? : Option (String × String) :=
      (pick "localizedState").map (·, "tier 1 localized")
      <|> (pick "baseOfOperationsState").map (·, "tier 2 base of operations")
      <|> (pick "directionControlState").map (·, "tier 3 direction and control")
      <|> (pick "employeeResidence").map (·, "tier 4 residence")
    match chosen? with
    | none => []
    | some (st, tier) =>
      match uiContribOf table st with
      | none => []
      | some (p, c) =>
        let (subject, rate, amt) := amountOf c raw w
        [charge .sscEmployer s!"{p.stateName} localized UI (4-tier cascade)" w (fun _ => subject) (fun _ => amt)
          (level := .state) (bearer := .employer)
          (statute := s!"Cal. Unemp. Ins. Code §§ 602-603; N.Y. Lab. Law § 511 (2026): 4-tier localization selected {st} ({tier}), wages {w}, subject {subject}, rate {rate} x 1e-8")]
  -- 3. Cal. Unemp. Ins. Code §§ 930.1, 930.5; N.Y. Lab. Law § 518(1)(b): prior-state SUTA wage-base credit on transfer
  let xfer : List Charge :=
    if !TaxKernel.K.«employeeTransferred».bool raw then [] else
    let newSt := (TaxKernel.K.«newState».str raw).toUpper
    if newSt == "" then [] else
    match uiContribOf table newSt with
    | none => []
    | some (p, c) =>
      let prior := pos (TaxKernel.K.«priorStateUiTaxedWages».int raw)
      let newW := pos (intField raw s!"{newSt.toLower}Wages" (TaxKernel.K.«newStateWages».int raw (TaxKernel.K.«wages».int raw)))
      let remBase := if c.wageBase > 0 then pos (c.wageBase - prior) else newW
      let subject := min newW remBase
      let rate := pos (match c.rateKey with | some k => (pctE8? raw k.name).getD c.rateE8 | none => c.rateE8)
      let amt := divR .halfUp (subject * rate) 100000000
      [charge .sscEmployer s!"{p.stateName} transfer SUTA UI (prior-state credit)" newW (fun _ => subject) (fun _ => amt)
        (level := .state) (bearer := .employer)
        (statute := s!"Cal. Unemp. Ins. Code §§ 930.1, 930.5; N.Y. Lab. Law § 518(1)(b) (2026): new-state {newSt} base {c.wageBase} less prior-state UI wages {prior} = remaining {remBase}, subject {subject}, rate {rate} x 1e-8")]
  -- 4. 20 NYCRR § 171.6(b)(3); TSB-M-12(5)I: NY 14-day nonresident employer withholding safe harbor
  let nyWh : List Charge :=
    if !TaxKernel.K.«nyWorkDays».has raw then [] else
    let days := pos (TaxKernel.K.«nyWorkDays».int raw)
    let res := (TaxKernel.K.«employeeResidence».str raw).toUpper
    let nyW := pos (TaxKernel.K.«annualNyWages».int raw (TaxKernel.K.«wages».int raw))
    let exempt := res != "NY" && days ≤ 14
    let sub := if exempt then 0 else nyW
    let amt := if exempt then 0 else nyWhTax nyW
    [charge .payroll "New York nonresident employer withholding (14-day safe harbor)" nyW (fun _ => sub) (fun _ => amt)
      (level := .state) (bearer := .employer)
      (statute := s!"20 NYCRR § 171.6(b)(3); TSB-M-12(5)I (2026): NY workdays {days}, residence {res}, exempt={exempt}")]
  -- 5. 35 ILCS 5/701(a-5); 35 ILCS 5/304(a)(2)(B)(iii): IL 30-day mobile-workforce withholding exemption
  let ilWh : List Charge :=
    if !TaxKernel.K.«ilWorkDays».has raw then [] else
    let days := pos (TaxKernel.K.«ilWorkDays».int raw)
    let res := (TaxKernel.K.«employeeResidence».str raw).toUpper
    let w := pos (TaxKernel.K.«wages».int raw)
    let totDays := max 1 (TaxKernel.K.«totalWorkDays».int raw 260)
    let exempt := res != "IL" && days ≤ 30
    let sub := if exempt then 0 else divR .halfUp (w * min days totDays) totDays
    let amt := if exempt then 0 else ilWhTax sub
    [charge .payroll "Illinois nonresident employer withholding (30-day mobile workforce)" w (fun _ => sub) (fun _ => amt)
      (level := .state) (bearer := .employer)
      (statute := s!"35 ILCS 5/701(a-5); 35 ILCS 5/304(a)(2)(B)(iii); 35 ILCS 5/201(b)(5.4) (2026): IL workdays {days}/{totDays}, residence {res}, exempt={exempt}")]
  -- 6. Conn. Gen. Stat. § 12-711(b)(2)(A)-(B): CT 15-day nonresident withholding & sourcing exemption
  let ctWh : List Charge :=
    if !TaxKernel.K.«ctWorkDays».has raw then [] else
    let days := pos (TaxKernel.K.«ctWorkDays».int raw)
    let res := (TaxKernel.K.«employeeResidence».str raw).toUpper
    let w := pos (TaxKernel.K.«wages».int raw)
    let totDays := max 1 (TaxKernel.K.«totalWorkDays».int raw 260)
    let exempt := res != "CT" && days ≤ 15
    let sub := if exempt then 0 else divR .halfUp (w * min days totDays) totDays
    let amt := if exempt then 0 else ctWhTax sub
    [charge .payroll "Connecticut nonresident employer withholding (15-day safe harbor)" w (fun _ => sub) (fun _ => amt)
      (level := .state) (bearer := .employer)
      (statute := s!"Conn. Gen. Stat. § 12-711(b)(2)(A)-(B); § 12-700 (2026): CT workdays {days}/{totDays}, residence {res}, exempt={exempt}")]
  -- 7. Ariz. Rev. Stat. § 43-403(A)(5) (<60 days) & W. Va. Code § 11-21-31 / § 11-21-71 (<=30 days)
  let azWh : List Charge :=
    if !TaxKernel.K.«azWorkDays».has raw then [] else
    let days := pos (TaxKernel.K.«azWorkDays».int raw)
    let res := (TaxKernel.K.«employeeResidence».str raw).toUpper
    let w := pos (TaxKernel.K.«wages».int raw)
    let totDays := max 1 (TaxKernel.K.«totalWorkDays».int raw 260)
    let exempt := res != "AZ" && days < 60
    let sub := if exempt then 0 else divR .halfUp (w * min days totDays) totDays
    let amt := if exempt then 0 else azWhTax sub
    [charge .payroll "Arizona nonresident employer withholding (60-day safe harbor)" w (fun _ => sub) (fun _ => amt)
      (level := .state) (bearer := .employer)
      (statute := s!"Ariz. Rev. Stat. § 43-403(A)(5), § 43-1011(A)(7) (2026): AZ workdays {days}/{totDays}, residence {res}, exempt={exempt}")]
  let wvWh : List Charge :=
    if !TaxKernel.K.«wvWorkDays».has raw then [] else
    let days := pos (TaxKernel.K.«wvWorkDays».int raw)
    let res := (TaxKernel.K.«employeeResidence».str raw).toUpper
    let w := pos (TaxKernel.K.«wages».int raw)
    let totDays := max 1 (TaxKernel.K.«totalWorkDays».int raw 260)
    let exempt := res != "WV" && days ≤ 30
    let sub := if exempt then 0 else divR .halfUp (w * min days totDays) totDays
    let amt := if exempt then 0 else wvWhTax sub
    [charge .payroll "West Virginia nonresident employer withholding (30-day safe harbor)" w (fun _ => sub) (fun _ => amt)
      (level := .state) (bearer := .employer)
      (statute := s!"W. Va. Code §§ 11-21-31, 11-21-71, 11-21-4j (2026): WV workdays {days}/{totDays}, residence {res}, exempt={exempt}")]
  -- 8. Va. Code § 58.1-461; Form VA-4: VA nonresident commuter reciprocity (DC, KY, MD, PA, WV)
  let vaWh : List Charge :=
    if (TaxKernel.K.«workState».str raw).toUpper != "VA" then [] else
    if !(TaxKernel.K.«va4Filed».has raw || TaxKernel.K.«employeeResidence».has raw) then [] else
    let w := pos (TaxKernel.K.«wages».int raw)
    if w <= 0 then [] else
    let res := (TaxKernel.K.«employeeResidence».str raw).toUpper
    let exempt := ["DC", "KY", "MD", "PA", "WV"].contains res && TaxKernel.K.«va4Filed».bool raw
    let sub := if exempt then 0 else w
    let amt := if exempt then 0 else vaWhTax w
    [charge .payroll "Virginia nonresident employer withholding (Form VA-4 reciprocity)" w (fun _ => sub) (fun _ => amt)
      (level := .state) (bearer := .employer)
      (statute := s!"Va. Code §§ 58.1-461, 58.1-320; Form VA-4 (2026): residence {res}, va4Filed={TaxKernel.K.«va4Filed».bool raw}, exempt={exempt}")]
  -- 9. 50 U.S.C. § 4001(a)(2)-(3), (c); IRS Pub. 15 (2026): MSRRA military spouse duty-station withholding exemption
  let msrraWh : List Charge :=
    if !TaxKernel.K.«militarySpouse».bool raw then [] else
    let duty := (TaxKernel.K.«dutyStationState».str raw).toUpper
    if duty == "" then [] else
    let dom := (TaxKernel.K.«electedDomicileState».str raw).toUpper
    let w := pos (TaxKernel.K.«wages».int raw)
    if dom == "" || dom == duty then [] else
    [charge .payroll s!"{duty} duty-station employer withholding (MSRRA military spouse)" w (fun _ => 0) (fun _ => 0)
      (level := .state) (bearer := .employer)
      (statute := s!"50 U.S.C. § 4001(a)(2)-(3), (c); IRS Pub. 15 (2026): duty station {duty}, elected domicile {dom}, exempt=true")]
  cwc ++ loc ++ xfer ++ nyWh ++ ilWh ++ ctWh ++ azWh ++ wvWh ++ vaWh ++ msrraWh

def engineCharges (table : List (String × PayrollParams)) (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  interstateCharges table g ++
  if g.entity == .company then [] else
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
    s!"2200 grade C: {p.stateName} 2026 payroll contributions by the parameter engine (UsGlobal/PayrollEngine26.lean): employer unemployment insurance at the statutory new-employer rate unless the adult gives stateUiRatePct (the assigned rate, percent); one employer per adult, taken to meet every employer-size condition unless the adult gives employerEmployees; self-employment not covered" ++
      (if p.notModelled.isEmpty then "" else "; not modelled: " ++ "; ".intercalate p.notModelled)

end UsGlobal.PayrollEngine26
