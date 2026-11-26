import TaxKernel.Global2

/-!
# EC 7: Aporte al IESS de afiliados voluntarios y autónomos (2300), generated (2026-11-23)

Kind `flat_on_base`, input `wages`.
2025: PwC WWTS Ecuador individual other taxes, reviewed 29.9.2025 (copy of 7.11.2025) and 23.7.2026: voluntary and self-employed contributors to the IESS pay 17.6 % of their declared income (employees 9.45 %, employers 12.15 %) in both editions. The minimum declared base is the salario basico unificado (USD 470 in 2025; USD 482 in 2026, as an earlier pass recorded from news).
2026: PwC WWTS Ecuador individual other taxes, reviewed 29.9.2025 (copy of 7.11.2025) and 23.7.2026: voluntary and self-employed contributors to the IESS pay 17.6 % of their declared income (employees 9.45 %, employers 12.15 %) in both editions. The minimum declared base is the salario basico unificado (USD 470 in 2025; USD 482 in 2026, as an earlier pass recorded from news).
Parameters:
* IESS contribution of voluntary / self-employed contributors on declared income (minimum declared base, USD a year = 12 x the monthly salario basico unificado): 17.6 % floor 5640 (2025) -> 17.6 % floor 5784 (2026, from 2026-01-01); Ley de Seguridad Social; IESS resolutions (afiliacion voluntaria)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace EcGlobal.F3Wages7
open TaxKernel TaxKernel.Global

def name : String := "2300 Aporte al IESS de afiliados voluntarios y autónomos (F3)"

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
  [{ name := "Aporte al IESS de afiliados voluntarios y autónomos (17,6 %)", oecd := .sscSelf, level := .social, bearer := .entity, field := .selfEmployment, rules := [{ rateNum := 22, rateDen := 125, floor := 5640, statute := "Ley de Seguridad Social; IESS resolutions (afiliacion voluntaria): 17.6 % of the declared income, base not below the salario basico unificado (USD 470 a month in 2025)" }] }]

def levies26 : List WLevy :=
  [{ name := "Aporte al IESS de afiliados voluntarios y autónomos (17,6 %)", oecd := .sscSelf, level := .social, bearer := .entity, field := .selfEmployment, rules := [{ rateNum := 22, rateDen := 125, floor := 5784, statute := "Ley de Seguridad Social; IESS resolutions (afiliacion voluntaria): 17.6 % of the declared income, base not below the salario basico unificado (USD 482 a month in 2026)" }] }]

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

def family25 : Family := { name := name, covers := [.sscSelf], run := fun _ g _ => charges levies25 g }
def family26 : Family := { name := name, covers := [.sscSelf], run := fun _ g _ => charges levies26 g }
def notes25 (g : CanonGlobal) : List String := unknownNotes levies25 g
def notes26 (g : CanonGlobal) : List String := unknownNotes levies26 g

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [992]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"selfEmployment\":2820}]}}") == [992]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"selfEmployment\":11280}]}}") == [1985]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"selfEmployment\":50000}]}}") == [8800]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [528000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [1017]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"selfEmployment\":2892}]}}") == [1017]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"selfEmployment\":11568}]}}") == [2035]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"selfEmployment\":50000}]}}") == [8800]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [528000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}")).length == 0

end EcGlobal.F3Wages7
