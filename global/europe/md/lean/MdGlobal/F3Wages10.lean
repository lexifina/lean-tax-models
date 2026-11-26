import TaxKernel.Global2

/-!
# MD 10: Contribuții de asigurări sociale de stat (angajator) (2200), generated (2026-11-23)

Kind `flat_on_base`, input `wages`.
2025: Codul fiscal consolidated text of 20.11.2026 (MF link) screened article by article for amendment notes in force 2025-2027 (Laws 214/2024, 187/2025, 139/2025, 140/2025, 228/2025, 318/2025, 12/2026, 41/2026, 54/2026, 111/2026, 112/2026, 235/2026, 247/2026). Employer social contribution 24 % of gross pay (PwC individual and corporate other taxes 24.6.2026); contributions are set by the yearly social-insurance budget law, not the Tax Code (not read).
2026: Codul fiscal consolidated text of 20.11.2026 (MF link) screened article by article for amendment notes in force 2025-2027 (Laws 214/2024, 187/2025, 139/2025, 140/2025, 228/2025, 318/2025, 12/2026, 41/2026, 54/2026, 111/2026, 112/2026, 235/2026, 247/2026). Employer social contribution 24 % of gross pay (PwC individual and corporate other taxes 24.6.2026); contributions are set by the yearly social-insurance budget law, not the Tax Code (not read).
Parameters:
* employer social security contribution (BASS): 24 % (2025) -> 24 % (2026); Legea bugetului asigurarilor sociale de stat (annual), anexa; PwC Other taxes

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MdGlobal.F3Wages10
open TaxKernel TaxKernel.Global

def name : String := "2200 Contribuții de asigurări sociale de stat (angajator) (F3)"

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
  match l.rules.find? (fun r => r.risk.isEmpty || r.risk.contains risk) with
  | some r => (some r, false)
  | none => (none, l.rules.any fun r => !r.risk.isEmpty)

def baseOf (r : WRule) (amt : Int) : Int :=
  let b := if r.floor > amt then r.floor else amt
  if 0 ≤ r.cap then min b r.cap else b

def levies25 : List WLevy :=
  [{ name := "Contribuția de asigurări sociale de stat (angajator, 24 %)", oecd := .sscEmployer, level := .social, bearer := .employer, field := .wages, rules := [{ rateNum := 6, rateDen := 25, statute := "Legea bugetului asigurarilor sociale de stat (annual), anexa: employer 24 % of gross pay, meal tickets and other remuneration (PwC Moldova other taxes)" }] }]

def levies26 : List WLevy :=
  [{ name := "Contribuția de asigurări sociale de stat (angajator, 24 %)", oecd := .sscEmployer, level := .social, bearer := .employer, field := .wages, rules := [{ rateNum := 6, rateDen := 25, statute := "Legea bugetului asigurarilor sociale de stat (annual), anexa: employer 24 % of gross pay, meal tickets and other remuneration (PwC Moldova other taxes)" }] }]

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

def family25 : Family := { name := name, covers := [.sscEmployer], run := fun _ g _ => charges levies25 g }
def family26 : Family := { name := name, covers := [.sscEmployer], run := fun _ g _ => charges levies26 g }
def notes25 (g : CanonGlobal) : List String := unknownNotes levies25 g
def notes26 (g : CanonGlobal) : List String := unknownNotes levies26 g

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000}]}}") == [240]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":50000}]}}") == [12000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000}]}}") == [720000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000}]}}") == [240]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":50000}]}}") == [12000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000}]}}") == [720000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}")).length == 0

end MdGlobal.F3Wages10
