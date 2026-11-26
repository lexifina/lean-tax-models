import TaxKernel.Global2

/-!
# SV 20: ISSS (patrono, 7,5 %) (2200), generated (2026-11-23)

Kind `flat_on_base`, input `wages`.
2025: PwC WWTS El Salvador (all pages last reviewed 27.9.2026; significant developments list only D.L. 544/2026 art. 158 CT, D.L. 568/2026 art. 28 LISR interpretation and the Quincena 25 law). ISSS employer 7.50 % (employee 3 %) on monthly salary up to USD 1,000; above that a flat USD 75 employer / USD 30 employee: the US$ ceiling the 2025 model lacked (2025 incomplete). No 2025-26 change listed. Buildable: employer 7.5 % of min(monthly wage, 1,000).
2026: PwC WWTS El Salvador (all pages last reviewed 27.9.2026; significant developments list only D.L. 544/2026 art. 158 CT, D.L. 568/2026 art. 28 LISR interpretation and the Quincena 25 law). ISSS employer 7.50 % (employee 3 %) on monthly salary up to USD 1,000; above that a flat USD 75 employer / USD 30 employee: the US$ ceiling the 2025 model lacked (2025 incomplete). No 2025-26 change listed. Buildable: employer 7.5 % of min(monthly wage, 1,000).
Parameters:
* ISSS employer rate and monthly ceiling: 7.5 % cap 12000 (2025) -> 7.5 % cap 12000 (2026); Ley del Seguro Social art. 29; Reglamento para la Aplicacion del Regimen del Seguro Social art. 3

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace SvGlobal.X4Wages20
open TaxKernel TaxKernel.Global

def name : String := "2200 ISSS (patrono, 7,5 %) (X4)"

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
  [{ name := "ISSS (patrono, 7,5 %)", oecd := .sscEmployer, level := .social, bearer := .employer, field := .wages, rules := [{ rateNum := 3, rateDen := 40, cap := 12000, statute := "Ley del Seguro Social art. 29 (employer 7.5 %); Reglamento para la Aplicacion del Regimen del Seguro Social art. 3 (monthly ceiling USD 1,000): 7.5 % of the monthly salary up to USD 1,000 (PwC El Salvador other taxes)" }] }]

def levies26 : List WLevy :=
  [{ name := "ISSS (patrono, 7,5 %)", oecd := .sscEmployer, level := .social, bearer := .employer, field := .wages, rules := [{ rateNum := 3, rateDen := 40, cap := 12000, statute := "Ley del Seguro Social art. 29 (employer 7.5 %); Reglamento para la Aplicacion del Regimen del Seguro Social art. 3 (monthly ceiling USD 1,000): 7.5 % of the monthly salary up to USD 1,000 (PwC El Salvador other taxes)" }] }]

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

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000}]}}") == [75]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":6000}]}}") == [450]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":24000}]}}") == [900]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":50000}]}}") == [900]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000}]}}") == [900]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000}]}}") == [75]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":6000}]}}") == [450]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":24000}]}}") == [900]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":50000}]}}") == [900]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000}]}}") == [900]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}")).length == 0

end SvGlobal.X4Wages20
