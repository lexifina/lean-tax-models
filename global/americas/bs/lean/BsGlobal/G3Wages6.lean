import TaxKernel.Global2

/-!
# BS 6: Self-employed National Insurance (2300), generated (2026-11-23)

Kind `flat_on_base`, input `wages`.
2025: Deloitte Bahamas Highlights 2026 (updated January 2026) and 2025 (updated January 2025), both read: employee 4.65 %, employer 6.65 %, self-employed 10.3 %, ceiling BSD 3,510 a month / 810 a week since the July 2024 biennial adjustment. Biennial adjustment of 1.7.2026 (2010 amendments to the NI Regulations): ceiling 810 -> 830 a week, 3,510 -> 3,597 a month (Tribune 4.6.2026 and Nassau Guardian 8.6.2026, read only through search-result extracts: tribune242.com, nib-bahamas.com did not resolve;-). Rates unchanged. NOTE: the 2025 model uses the last printed ceiling BSD 2,600 a month (reg. 52); the 2025 administrative ceiling was 3,510 (errata). Self-employed: 10.3 % of average insurable income up to the same ceiling (not modelled in 2025).
2026: Deloitte Bahamas Highlights 2026 (updated January 2026) and 2025 (updated January 2025), both read: employee 4.65 %, employer 6.65 %, self-employed 10.3 %, ceiling BSD 3,510 a month / 810 a week since the July 2024 biennial adjustment. Biennial adjustment of 1.7.2026 (2010 amendments to the NI Regulations): ceiling 810 -> 830 a week, 3,510 -> 3,597 a month (Tribune 4.6.2026 and Nassau Guardian 8.6.2026, read only through search-result extracts: tribune242.com, nib-bahamas.com did not resolve;-). Rates unchanged. NOTE: the 2025 model uses the last printed ceiling BSD 2,600 a month (reg. 52); the 2025 administrative ceiling was 3,510 (errata). Self-employed: 10.3 % of average insurable income up to the same ceiling (not modelled in 2025).
Parameters:
* self-employed NI: 10.3 % cap 42120 (2025) -> 10.3 % cap 42120 (2026); NI Act Fifth Schedule; NI Regulations biennial adjustment
* self-employed NI: None (2025) -> 10.3 % cap 43164 (2026, from 2026-07-01); NI Act Fifth Schedule; NI Regulations biennial adjustment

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
  [{ name := "Self-employed National Insurance", oecd := .sscSelf, level := .social, bearer := .entity, field := .selfEmployment, rules := [{ rateNum := 103, rateDen := 1000, cap := 42120, statute := "National Insurance Act (Bahamas), Fifth Schedule and NI Regulations (biennial adjustment of the ceiling): self-employed 10.3 % of average insurable income to the ceiling (BSD 3,510 a month)" }] }]

def levies26 : List WLevy :=
  [{ name := "Self-employed National Insurance", oecd := .sscSelf, level := .social, bearer := .entity, field := .selfEmployment, rules := [{ rateNum := 103, rateDen := 1000, cap := 42120, toDate := "2026-07-01", statute := "National Insurance Act (Bahamas), Fifth Schedule and NI Regulations (biennial adjustment of the ceiling): self-employed 10.3 % of average insurable income to the ceiling (BSD 3,510 a month to 30.6.2026)" },
     { rateNum := 103, rateDen := 1000, cap := 43164, fromDate := "2026-07-01", statute := "National Insurance Act (Bahamas), Fifth Schedule and NI Regulations (biennial adjustment of the ceiling): self-employed 10.3 % of average insurable income to the ceiling (BSD 3,597 a month from 1.7.2026, NIB biennial adjustment)" }] }]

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

#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [103]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":21060}]}}") == [2169]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":50000}]}}") == [4338]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":84240}]}}") == [4338]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [4338]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [103]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [103]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [103]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-30\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [103]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-12-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [103]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":21060}]}}") == [2169]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":21582}]}}") == [2222]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":21582}]}}") == [2222]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":21582}]}}") == [2222]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-30\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":21582}]}}") == [2222]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-12-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":21582}]}}") == [2222]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":50000}]}}") == [4445]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":84240}]}}") == [4445]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":86328}]}}") == [4445]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":86328}]}}") == [4338]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":86328}]}}") == [4445]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-30\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":86328}]}}") == [4338]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-12-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":86328}]}}") == [4445]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [4445]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [4338]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [4445]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-30\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [4338]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-12-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [4445]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40}]}}")).length == 0

end BsGlobal.G3Wages6
