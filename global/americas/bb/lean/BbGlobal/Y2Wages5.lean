import TaxKernel.Global2

/-!
# BB 5: Self-employed National Insurance, levies and Health Service Contribution (2300), generated (2026-11-23)

Kind `flat_on_base`, input `wages`. (2026-11-23 RW2).
2025: RW2: self-employed NIS 17 % of insurable earnings (13.5 NI + 2 NCP + 0.5 training + 1 HSC) up to the ceiling, equal in both years; ceiling BBD 5,280 a month (1,219 a week) in 2025, BBD 5,360 a month from 1.1.2026 (1,238 a week from 5.1.2026) per the NIO notice, which states the rates are unchanged. Resilience and Regeneration Fund 0.25 % of gross earnings from 1.4.2025. Built from the earlier params; family kind flat_on_base with the ceiling as the cap.
2026: RW2: self-employed NIS 17 % of insurable earnings (13.5 NI + 2 NCP + 0.5 training + 1 HSC) up to the ceiling, equal in both years; ceiling BBD 5,280 a month (1,219 a week) in 2025, BBD 5,360 a month from 1.1.2026 (1,238 a week from 5.1.2026) per the NIO notice, which states the rates are unchanged. Resilience and Regeneration Fund 0.25 % of gross earnings from 1.4.2025. Built from the earlier params; family kind flat_on_base with the ceiling as the cap.
Parameters:
* self-employed NIS contribution rate (NI 13.50 + NCP 2.00 + training 0.50 + HSC 1.00): 17 % cap 63360 (2025) -> 17 % cap 64320 (2026, from 2026-01-01); National Insurance and Social Security Act Cap. 47 rates as published by the NIO
* Resilience and Regeneration Fund, self-employed (gross earnings) (to 31.3.2025): 0.10 % (2025) -> None (2026, from 2026-01-01); NIO table, Budgetary Proposals March 2025
* Resilience and Regeneration Fund, self-employed (gross earnings): 0.25 % (2025) -> 0.25 % (2026); NIO table, Budgetary Proposals March 2025

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace BbGlobal.Y2Wages5
open TaxKernel TaxKernel.Global

def name : String := "2300 Self-employed National Insurance, levies and Health Service Contribution (Y2)"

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
  [{ name := "Self-employed National Insurance, levies and Health Service Contribution", oecd := .sscSelf, level := .social, bearer := .entity, field := .selfEmployment, rules := [{ rateNum := 17, rateDen := 100, cap := 63360, statute := "National Insurance and Social Security Act Cap. 47, rates as published by the National Insurance Office: self-employed 17 % of insurable earnings (National Insurance 13.50, Non-Contributory 2.00, Training Levy 0.50, Health Service Contribution 1.00) up to the monthly ceiling (BBD 5,280 a month in 2025)" }] },
   { name := "Resilience and Regeneration Fund (Catastrophe Fund to 31.3.2025), self-employed", oecd := .sscSelf, level := .social, bearer := .entity, field := .selfEmployment, rules := [{ rateNum := 1, rateDen := 1000, toDate := "2025-04-01", statute := "National Insurance Office contribution table (Budgetary Proposals March 2025): Catastrophe Fund 0.10 % of gross earnings to 31.3.2025, no ceiling" },
     { rateNum := 1, rateDen := 400, fromDate := "2025-04-01", statute := "National Insurance Office contribution table (Budgetary Proposals March 2025): Resilience and Regeneration Fund 0.25 % of gross earnings from 1.4.2025, no ceiling" }] }]

def levies26 : List WLevy :=
  [{ name := "Self-employed National Insurance, levies and Health Service Contribution", oecd := .sscSelf, level := .social, bearer := .entity, field := .selfEmployment, rules := [{ rateNum := 17, rateDen := 100, cap := 64320, statute := "National Insurance and Social Security Act Cap. 47, rates as published by the National Insurance Office: self-employed 17 % of insurable earnings (National Insurance 13.50, Non-Contributory 2.00, Training Levy 0.50, Health Service Contribution 1.00) up to the monthly ceiling (BBD 5,360 a month from 1.1.2026, NIO notice)" }] },
   { name := "Resilience and Regeneration Fund (Catastrophe Fund to 31.3.2025), self-employed", oecd := .sscSelf, level := .social, bearer := .entity, field := .selfEmployment, rules := [{ rateNum := 1, rateDen := 400, statute := "National Insurance Office contribution table (Budgetary Proposals March 2025): Resilience and Regeneration Fund 0.25 % of gross earnings from 1.4.2025, no ceiling" }] }]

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

#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [170, 2]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [170, 1]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-04-01\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [170, 2]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-03-31\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [170, 1]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-12-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [170, 2]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":31680}]}}") == [5385, 79]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":31680}]}}") == [5385, 31]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-04-01\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":31680}]}}") == [5385, 79]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-03-31\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":31680}]}}") == [5385, 31]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-12-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":31680}]}}") == [5385, 79]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":50000}]}}") == [8500, 125]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":126720}]}}") == [10771, 316]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":126720}]}}") == [10771, 126]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-04-01\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":126720}]}}") == [10771, 316]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-03-31\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":126720}]}}") == [10771, 126]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-12-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":126720}]}}") == [10771, 316]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [10771, 7500]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [10771, 3000]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-04-01\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [10771, 7500]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-03-31\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [10771, 3000]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-12-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [10771, 7500]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [170, 2]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [170, 1]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-04-01\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [170, 2]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-03-31\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [170, 1]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-12-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [170, 2]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":50000}]}}") == [8500, 125]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [10771, 7500]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [10771, 3000]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-04-01\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [10771, 7500]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-03-31\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [10771, 3000]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-12-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [10771, 7500]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [170, 2]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":32160}]}}") == [5467, 80]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":50000}]}}") == [8500, 125]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":128640}]}}") == [10934, 321]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [10934, 7500]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":1000}]}}") == [170, 2]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":50000}]}}") == [8500, 125]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"selfEmployment\":3000000}]}}") == [10934, 7500]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40}]}}")).length == 0

end BbGlobal.Y2Wages5
