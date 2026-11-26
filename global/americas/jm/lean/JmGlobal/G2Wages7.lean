import TaxKernel.Global2

/-!
# JM 7: Self-employed NIS, NHT and education tax (2300), generated (2026-11-23)

Kind `flat_on_base`, input `wages`. (2026-11-23 RW2).
2025: RW2: Deloitte Jamaica Highlights 2025 (Jan 2025) and 2026 (Jan 2026), both read: self-employed NIS 6 % of earnings up to JMD 5 million a year, NHT 3 %, education tax 2.25 %; the same in both editions.
2026: RW2: Deloitte Jamaica Highlights 2025 (Jan 2025) and 2026 (Jan 2026), both read: self-employed NIS 6 % of earnings up to JMD 5 million a year, NHT 3 %, education tax 2.25 %; the same in both editions.
Parameters:
* self-employed NIS rate (ceiling JMD 5,000,000 a year): 6 % cap 5000000 (2025) -> 6 % cap 5000000 (2026); National Insurance Act
* self-employed NHT: 3 % (2025) -> 3 % (2026); NHT Act
* self-employed education tax: 2.25 % (2025) -> 2.25 % (2026); Education Tax Act

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace JmGlobal.G2Wages7
open TaxKernel TaxKernel.Global

def name : String := "2300 Self-employed NIS, NHT and education tax (G2)"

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
  [{ name := "National Insurance Scheme (self-employed, 6 %)", oecd := .sscSelf, level := .social, bearer := .entity, field := .selfEmployment, rules := [{ rateNum := 3, rateDen := 50, cap := 5000000, statute := "Deloitte Jamaica Highlights 2025 and 2026: self-employed NIS 6 % of earnings up to JMD 5,000,000 a year" }] },
   { name := "National Housing Trust (self-employed, 3 %)", oecd := .sscSelf, level := .social, bearer := .entity, field := .selfEmployment, rules := [{ rateNum := 3, rateDen := 100, statute := "Deloitte Jamaica Highlights 2025 and 2026: self-employed NHT 3 % of earnings" }] },
   { name := "Education tax (self-employed, 2.25 %)", oecd := .sscSelf, level := .social, bearer := .entity, field := .selfEmployment, rules := [{ rateNum := 9, rateDen := 400, statute := "Deloitte Jamaica Highlights 2025 and 2026: self-employed education tax 2.25 % of earnings" }] }]

def levies26 : List WLevy :=
  [{ name := "National Insurance Scheme (self-employed, 6 %)", oecd := .sscSelf, level := .social, bearer := .entity, field := .selfEmployment, rules := [{ rateNum := 3, rateDen := 50, cap := 5000000, statute := "Deloitte Jamaica Highlights 2025 and 2026: self-employed NIS 6 % of earnings up to JMD 5,000,000 a year" }] },
   { name := "National Housing Trust (self-employed, 3 %)", oecd := .sscSelf, level := .social, bearer := .entity, field := .selfEmployment, rules := [{ rateNum := 3, rateDen := 100, statute := "Deloitte Jamaica Highlights 2025 and 2026: self-employed NHT 3 % of earnings" }] },
   { name := "Education tax (self-employed, 2.25 %)", oecd := .sscSelf, level := .social, bearer := .entity, field := .selfEmployment, rules := [{ rateNum := 9, rateDen := 400, statute := "Deloitte Jamaica Highlights 2025 and 2026: self-employed education tax 2.25 % of earnings" }] }]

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

#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [60, 30, 22]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":50000}]}}") == [3000, 1500, 1125]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":2500000}]}}") == [150000, 75000, 56250]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [180000, 90000, 67500]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":10000000}]}}") == [300000, 300000, 225000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [60, 30, 22]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":50000}]}}") == [3000, 1500, 1125]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [180000, 90000, 67500]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [60, 30, 22]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":50000}]}}") == [3000, 1500, 1125]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [180000, 90000, 67500]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [60, 30, 22]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":50000}]}}") == [3000, 1500, 1125]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":2500000}]}}") == [150000, 75000, 56250]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [180000, 90000, 67500]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":10000000}]}}") == [300000, 300000, 225000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [60, 30, 22]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":50000}]}}") == [3000, 1500, 1125]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [180000, 90000, 67500]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [60, 30, 22]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":50000}]}}") == [3000, 1500, 1125]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [180000, 90000, 67500]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40}]}}")).length == 0

end JmGlobal.G2Wages7
