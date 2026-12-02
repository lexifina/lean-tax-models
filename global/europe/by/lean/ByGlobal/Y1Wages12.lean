import TaxKernel.Global2

/-!
# BY 12: Obligatory insurance contributions to the Fund of social protection (employer 28 % + 6 %, employee 1 %) (2200), generated (2026-11-23)

Kind `flat_on_base`, input `wages`. (2026-11-23 RW1).
2025: Statute read (Law of 15.7.2021 No. 118-Z, etalonline.by current text): art. 5 p. 1 pension insurance contributions of employers 28 % of the contribution base (24 % for agricultural producers under the single tax and for peasant farms; 5 % for consumer cooperatives, owners associations, gardening partnerships and disability organisations; 29 % for self-payers; 1 % for working citizens, i.e. the employee); art. 5 p. 2 social insurance contributions of employers 6 %; together 34 % employer, 1 % employee, on all pay of every kind accrued to working citizens (art. 4 p. 1). The annual cap of 60 times the average monthly wage in the republic applies to the natural persons paying for themselves, not to employer contributions on employees. Accident insurance (Belgosstrakh) is a separate contribution. The rates are the same as those of the 2025 model (34 % employer, 1 % employee); the text shows no 2025-26 amendment of art. 5 (no amending-law mark on the page read), hence unchanged. The earlier belief that a presidential decree sets them is wrong: art. 5 sets them and the President may only set other pension rates.
2026: Statute read (Law of 15.7.2021 No. 118-Z, etalonline.by current text): art. 5 p. 1 pension insurance contributions of employers 28 % of the contribution base (24 % for agricultural producers under the single tax and for peasant farms; 5 % for consumer cooperatives, owners associations, gardening partnerships and disability organisations; 29 % for self-payers; 1 % for working citizens, i.e. the employee); art. 5 p. 2 social insurance contributions of employers 6 %; together 34 % employer, 1 % employee, on all pay of every kind accrued to working citizens (art. 4 p. 1). The annual cap of 60 times the average monthly wage in the republic applies to the natural persons paying for themselves, not to employer contributions on employees. Accident insurance (Belgosstrakh) is a separate contribution. The rates are the same as those of the 2025 model (34 % employer, 1 % employee); the text shows no 2025-26 amendment of art. 5 (no amending-law mark on the page read), hence unchanged. The earlier belief that a presidential decree sets them is wrong: art. 5 sets them and the President may only set other pension rates.
Parameters:
* employer contribution, pension insurance (share of pay): 28 % (2025) -> 28 % (2026); Law 118-Z art. 5 p. 1
* employer contribution, social insurance (share of pay): 6 % (2025) -> 6 % (2026); Law 118-Z art. 5 p. 2
* employee contribution, pension insurance (share of pay): 1 % (2025) -> 1 % (2026); Law 118-Z art. 5 p. 1

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace ByGlobal.Y1Wages12
open TaxKernel TaxKernel.Global

def name : String := "2200 Obligatory insurance contributions to the Fund of social protection (employer 28 % + 6 %, employee 1 %) (Y1)"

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
  [{ name := "Взносы в ФСЗН на пенсионное страхование (наниматель, 28 %)", oecd := .sscEmployer, level := .social, bearer := .employer, field := .wages, rules := [{ rateNum := 7, rateDen := 25, statute := "Law 118-Z (obligatory insurance contributions to the Fund of social protection), art. 5: employer 28 % pension insurance" }] },
   { name := "Взносы в ФСЗН на социальное страхование (наниматель, 6 %)", oecd := .sscEmployer, level := .social, bearer := .employer, field := .wages, rules := [{ rateNum := 3, rateDen := 50, statute := "Law 118-Z (obligatory insurance contributions to the Fund of social protection), art. 5: employer 6 % social insurance (temporary disability, maternity, family benefits)" }] },
   { name := "Взносы в ФСЗН на пенсионное страхование (работник, 1 %)", oecd := .sscEmployee, level := .social, bearer := .entity, field := .wages, rules := [{ rateNum := 1, rateDen := 100, statute := "Law 118-Z (obligatory insurance contributions to the Fund of social protection), art. 5: employee 1 % pension insurance" }] }]

/-- The yearly ceiling of the contribution base for 2026 (3 Dec 2026). Law of 15 July 2021 No. 118-Z (pravo.by,
read 3 Dec 2026) art. 2: the object of the contributions of employers and of working citizens is payments of all
kinds «но не выше пятикратной величины средней заработной платы работников в республике за месяц, предшествующий
месяцу, за который уплачиваются обязательные страховые взносы». The ceiling is monthly; on a yearly wage it is
taken as five times the sum of the twelve preceding-month averages. Nominal average monthly wage, Belarusian
roubles (Eurasian Economic Commission statistics series of 11 November 2026, compiled from the national
statistics): December 2025 3 112.7; 2026: January 2 757.1, February 2 743.0, March 2 975.8, April 2 952.9, May
3 003.5, June 3 104.1, July 3 172.0, August 3 136.0, September 3 099.0. October and November 2026 were not yet
published: the September figure stands in for both. Sum 36 254.1; five times: 181 270 roubles a year, for pay spread
evenly over the year. -/
def byCap26 : Int := 181270

def levies26 : List WLevy :=
  [{ name := "Взносы в ФСЗН на пенсионное страхование (наниматель, 28 %)", oecd := .sscEmployer, level := .social, bearer := .employer, field := .wages, rules := [{ cap := byCap26, rateNum := 7, rateDen := 25, statute := "Law 118-Z (obligatory insurance contributions to the Fund of social protection), art. 5: employer 28 % pension insurance" }] },
   { name := "Взносы в ФСЗН на социальное страхование (наниматель, 6 %)", oecd := .sscEmployer, level := .social, bearer := .employer, field := .wages, rules := [{ cap := byCap26, rateNum := 3, rateDen := 50, statute := "Law 118-Z (obligatory insurance contributions to the Fund of social protection), art. 5: employer 6 % social insurance (temporary disability, maternity, family benefits)" }] },
   { name := "Взносы в ФСЗН на пенсионное страхование (работник, 1 %)", oecd := .sscEmployee, level := .social, bearer := .entity, field := .wages, rules := [{ cap := byCap26, rateNum := 1, rateDen := 100, statute := "Law 118-Z (obligatory insurance contributions to the Fund of social protection), art. 5: employee 1 % pension insurance" }] }]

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

def family25 : Family := { name := name, covers := [.sscEmployee, .sscEmployer], run := fun _ g _ => charges levies25 g }
def family26 : Family := { name := name, covers := [.sscEmployee, .sscEmployer], run := fun _ g _ => charges levies26 g }
def notes25 (g : CanonGlobal) : List String := unknownNotes levies25 g
def notes26 (g : CanonGlobal) : List String := unknownNotes levies26 g

#guard dues family25 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000}]}}") == [280, 60, 10]
#guard dues family25 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":50000}]}}") == [14000, 3000, 500]
#guard dues family25 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":3000000}]}}") == [840000, 180000, 30000]
#guard dues family25 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000}]}}") == [280, 60, 10]
#guard dues family25 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":50000}]}}") == [14000, 3000, 500]
#guard dues family25 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":3000000}]}}") == [840000, 180000, 30000]
#guard dues family25 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000}]}}") == [280, 60, 10]
#guard dues family25 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":50000}]}}") == [14000, 3000, 500]
#guard dues family25 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":3000000}]}}") == [840000, 180000, 30000]
#guard dues family25 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes25 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000}]}}") == [280, 60, 10]
#guard dues family26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":50000}]}}") == [14000, 3000, 500]
#guard dues family26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":3000000}]}}") == [50755, 10876, 1812]
#guard dues family26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000}]}}") == [280, 60, 10]
#guard dues family26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":50000}]}}") == [14000, 3000, 500]
#guard dues family26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":3000000}]}}") == [50755, 10876, 1812]
#guard dues family26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000}]}}") == [280, 60, 10]
#guard dues family26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":50000}]}}") == [14000, 3000, 500]
#guard dues family26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":3000000}]}}") == [50755, 10876, 1812]
#guard dues family26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40}]}}")).length == 0

end ByGlobal.Y1Wages12
