import TaxKernel.Global2

/-!
# BS 6: Self-employed National Insurance (2300), generated (2026-11-23)

Kind `flat_on_base`, input `wages`. Spec: National Insurance (Contributions) Regulations 30(1), LRO 1/2017; S.I. 37/2024 regulations 5 and 9.
2025: Official regulation 30(1): the contribution week uses income from the preceding calendar year; that base and first-year/retirement conditions are not input.
2026: Official regulation 30(1): the preceding-year base and first-year/retirement conditions are not input; July 2026 indexed ceiling unread.
Parameters:


An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace BsGlobal.G3Wages6
open TaxKernel TaxKernel.Global

def name : String := "2300 Self-employed National Insurance (G3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

structure WRule where
  rateNum : Int
  rateDen : Int
  floor : Int := 0
  cap : Int := -1
  risk : List String := []
  fromDate : String := ""
  toDate : String := ""
  statute : String := ""

inductive WField where
  | wages | selfEmployment | pension
  deriving BEq

structure WLevy where
  name : String
  oecd : Oecd
  level : Level
  bearer : Bearer
  field : WField
  rules : List WRule

def WField.of (f : WField) (a : Adult) : Int :=
  match f with
  | .wages => a.wages | .selfEmployment => a.selfEmployment | .pension => a.pension

/-- The first rule that applies: unconditional, or the adult's employer risk class is one of its classes (an absent class makes a
conditional rate unknown, never presumed). -/
def pick (l : WLevy) (g : CanonGlobal) (i : Nat) : Option WRule × Bool :=
  let risk := (employerOf g i).riskClass
  let d := eventDate g
  match l.rules.find? (fun r => (r.risk.isEmpty || r.risk.contains risk) && (r.fromDate == "" || !decide (d < r.fromDate)) && (r.toDate == "" || decide (d < r.toDate))) with
  | some r => (some r, false)
  | none => (none, l.rules.any fun r => !r.risk.isEmpty)

def baseOf (r : WRule) (amt : Int) : Int :=
  let b := if r.floor > amt then r.floor else amt
  if 0 ≤ r.cap then min b r.cap else b

def levies25 : List WLevy :=
  []

def levies26 : List WLevy :=
  []

def adultsOf (g : CanonGlobal) : List (Adult × Nat) :=
  if g.entity == .company then [] else g.household.adults.zipIdx

def charges (ls : List WLevy) (g : CanonGlobal) : List Charge :=
  ls.flatMap fun l => (adultsOf g).filterMap fun (a, i) =>
    if l.field.of a ≤ 0 then none else
    match (pick l g i).1 with
    | none => none
    | some r =>
      some (charge l.oecd l.name (l.field.of a) (fun _ => baseOf r (l.field.of a)) (fun x => divR .down (r.rateNum * x) r.rateDen)
        (event := "adult " ++ toString (i + 1)) (level := l.level) (bearer := l.bearer) (statute := r.statute))

/-- A conditional rate whose fact (the adult's `employerRiskClass`) is not given: listed, never charged. -/
def unknownNotes (ls : List WLevy) (g : CanonGlobal) : List String :=
  ls.flatMap fun l => (adultsOf g).filterMap fun (a, i) =>
    if l.field.of a ≤ 0 then none else
    if (pick l g i).2 then
      some (l.oecd.code ++ " " ++ l.name ++ ": adult " ++ toString (i + 1) ++ ": the rate depends on the employer's risk class (\"employerRiskClass\"), not given or not one of the classes read (not computed, incomplete)")
    else none

def family25 : Family := { name := name, covers := [], run := fun _ g _ => charges levies25 g }
def family26 : Family := { name := name, covers := [], run := fun _ g _ => charges levies26 g }
def notes25 (g : CanonGlobal) : List String :=
  if g.entity != .company && g.household.adults.any (·.selfEmployment > 0) then
    ["2300 Self-employed National Insurance: prior-calendar-year income, first-year employment history and retirement-benefit status are not in the household input (Contributions Regulations reg. 30 and Fifth Schedule); contribution not computed"]
  else []
def notes26 (g : CanonGlobal) : List String :=
  if g.entity != .company && g.household.adults.any (·.selfEmployment > 0) then
    ["2300 Self-employed National Insurance: prior-calendar-year income, first-year employment history, retirement-benefit status and July 2026 indexed ceiling are not established by the household input and official annual notice (Contributions Regulations reg. 30 and Fifth Schedule); contribution not computed"]
  else []

#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40}]}}")).length == 0

end BsGlobal.G3Wages6
