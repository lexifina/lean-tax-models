import TaxKernel.Global2

/-!
# VE 15: IVSS, Régimen Prestacional de Empleo and INCES (employer) (2200), generated (2026-11-23)

Kind `flat_on_base`, input `wages`.
2025: PwC WWTS Venezuela individual other taxes (reviewed 30.9.2026) table of contributions: IVSS employer 9, 10 or 11 % by the company's risk class on wages up to five minimum salaries, employment regime 2 % up to ten minimum salaries, INCES 2 % of total wages; minimum monthly salary VES 130 since 15.3.2022 (so the ceilings are VES 650 and 1 300 a month in both years). Deloitte Highlights 2026 gives the same employment and INCES rates (it prints the IVSS employer range as 10-12 %; PwC's table is used). No 2025 act (CIAT Observatorio 2025 list) and no 2026 act (R5 screen of the 2026 gaceta sumarios) changes these laws or the minimum salary, so 2025 = 2026.
2026: PwC WWTS Venezuela individual other taxes (reviewed 30.9.2026) table of contributions: IVSS employer 9, 10 or 11 % by the company's risk class on wages up to five minimum salaries, employment regime 2 % up to ten minimum salaries, INCES 2 % of total wages; minimum monthly salary VES 130 since 15.3.2022 (so the ceilings are VES 650 and 1 300 a month in both years). Deloitte Highlights 2026 gives the same employment and INCES rates (it prints the IVSS employer range as 10-12 %; PwC's table is used). No 2025 act (CIAT Observatorio 2025 list) and no 2026 act (R5 screen of the 2026 gaceta sumarios) changes these laws or the minimum salary, so 2025 = 2026.
Parameters:
* IVSS employer rate by risk class (minimum / medium / maximum) minimum: 9 % cap 7800 risk minimum (2025) -> 9 % cap 7800 risk minimum (2026); Ley del Seguro Social and its Reglamento (risk classes); LOSSS transition rules
* IVSS employer rate by risk class (minimum / medium / maximum) medium: 10 % cap 7800 risk medium (2025) -> 10 % cap 7800 risk medium (2026); Ley del Seguro Social and its Reglamento (risk classes); LOSSS transition rules
* IVSS employer rate by risk class (minimum / medium / maximum) maximum: 11 % cap 7800 risk maximum (2025) -> 11 % cap 7800 risk maximum (2026); Ley del Seguro Social and its Reglamento (risk classes); LOSSS transition rules
* Regimen Prestacional de Empleo employer rate (ceiling ten minimum salaries, VES 1 300 a month): 2 % cap 15600 (2025) -> 2 % cap 15600 (2026); Ley del Regimen Prestacional de Empleo
* INCES employer rate on total wages (no ceiling): 2 % (2025) -> 2 % (2026); Ley del INCES (2014)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace VeGlobal.F3Wages15
open TaxKernel TaxKernel.Global

def name : String := "2200 IVSS, Régimen Prestacional de Empleo and INCES (employer) (F3)"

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
  [{ name := "IVSS aporte patronal (por clase de riesgo)", oecd := .sscEmployer, level := .social, bearer := .employer, field := .wages, rules := [{ rateNum := 9, rateDen := 100, cap := 7800, risk := ["minimum"], statute := "Ley del Seguro Social and its Reglamento: employer 9 % for the minimum risk class, wages up to five minimum salaries (VES 650 a month)" },
     { rateNum := 1, rateDen := 10, cap := 7800, risk := ["medium"], statute := "Ley del Seguro Social and its Reglamento: employer 10 % for the medium risk class, wages up to five minimum salaries (VES 650 a month)" },
     { rateNum := 11, rateDen := 100, cap := 7800, risk := ["maximum"], statute := "Ley del Seguro Social and its Reglamento: employer 11 % for the maximum risk class, wages up to five minimum salaries (VES 650 a month)" }] },
   { name := "Régimen Prestacional de Empleo aporte patronal (2 %)", oecd := .sscEmployer, level := .social, bearer := .employer, field := .wages, rules := [{ rateNum := 1, rateDen := 50, cap := 15600, statute := "Ley del Regimen Prestacional de Empleo: employer 2 % of wages up to ten minimum salaries (VES 1 300 a month)" }] },
   { name := "INCES aporte patronal (2 %)", oecd := .sscEmployer, level := .social, bearer := .employer, field := .wages, rules := [{ rateNum := 1, rateDen := 50, statute := "Ley del INCES (2014): employer 2 % of the total wages and salaries paid" }] }]

def levies26 : List WLevy :=
  [{ name := "IVSS aporte patronal (por clase de riesgo)", oecd := .sscEmployer, level := .social, bearer := .employer, field := .wages, rules := [{ rateNum := 9, rateDen := 100, cap := 7800, risk := ["minimum"], statute := "Ley del Seguro Social and its Reglamento: employer 9 % for the minimum risk class, wages up to five minimum salaries (VES 650 a month)" },
     { rateNum := 1, rateDen := 10, cap := 7800, risk := ["medium"], statute := "Ley del Seguro Social and its Reglamento: employer 10 % for the medium risk class, wages up to five minimum salaries (VES 650 a month)" },
     { rateNum := 11, rateDen := 100, cap := 7800, risk := ["maximum"], statute := "Ley del Seguro Social and its Reglamento: employer 11 % for the maximum risk class, wages up to five minimum salaries (VES 650 a month)" }] },
   { name := "Régimen Prestacional de Empleo aporte patronal (2 %)", oecd := .sscEmployer, level := .social, bearer := .employer, field := .wages, rules := [{ rateNum := 1, rateDen := 50, cap := 15600, statute := "Ley del Regimen Prestacional de Empleo: employer 2 % of wages up to ten minimum salaries (VES 1 300 a month)" }] },
   { name := "INCES aporte patronal (2 %)", oecd := .sscEmployer, level := .social, bearer := .employer, field := .wages, rules := [{ rateNum := 1, rateDen := 50, statute := "Ley del INCES (2014): employer 2 % of the total wages and salaries paid" }] }]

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

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000,\"employerRiskClass\":\"maximum\"}]}}") == [110, 20, 20]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3900,\"employerRiskClass\":\"maximum\"}]}}") == [429, 78, 78]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":15600,\"employerRiskClass\":\"maximum\"}]}}") == [858, 312, 312]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":50000,\"employerRiskClass\":\"maximum\"}]}}") == [858, 312, 1000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000,\"employerRiskClass\":\"maximum\"}]}}") == [858, 312, 60000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000,\"employerRiskClass\":\"medium\"}]}}") == [100, 20, 20]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3900,\"employerRiskClass\":\"medium\"}]}}") == [390, 78, 78]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":15600,\"employerRiskClass\":\"medium\"}]}}") == [780, 312, 312]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":50000,\"employerRiskClass\":\"medium\"}]}}") == [780, 312, 1000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000,\"employerRiskClass\":\"medium\"}]}}") == [780, 312, 60000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000,\"employerRiskClass\":\"minimum\"}]}}") == [90, 20, 20]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3900,\"employerRiskClass\":\"minimum\"}]}}") == [351, 78, 78]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":15600,\"employerRiskClass\":\"minimum\"}]}}") == [702, 312, 312]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":50000,\"employerRiskClass\":\"minimum\"}]}}") == [702, 312, 1000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000,\"employerRiskClass\":\"minimum\"}]}}") == [702, 312, 60000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000}]}}") == [20, 20]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":7800}]}}") == [156, 156]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":31200}]}}") == [312, 624]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":50000}]}}") == [312, 1000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000}]}}") == [312, 60000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000}]}}") == [20, 20]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":50000}]}}") == [312, 1000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000}]}}") == [312, 60000]
#guard (notes25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000,\"employerRiskClass\":\"maximum\"}]}}") == [110, 20, 20]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3900,\"employerRiskClass\":\"maximum\"}]}}") == [429, 78, 78]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":15600,\"employerRiskClass\":\"maximum\"}]}}") == [858, 312, 312]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":50000,\"employerRiskClass\":\"maximum\"}]}}") == [858, 312, 1000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000,\"employerRiskClass\":\"maximum\"}]}}") == [858, 312, 60000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000,\"employerRiskClass\":\"medium\"}]}}") == [100, 20, 20]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3900,\"employerRiskClass\":\"medium\"}]}}") == [390, 78, 78]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":15600,\"employerRiskClass\":\"medium\"}]}}") == [780, 312, 312]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":50000,\"employerRiskClass\":\"medium\"}]}}") == [780, 312, 1000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000,\"employerRiskClass\":\"medium\"}]}}") == [780, 312, 60000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000,\"employerRiskClass\":\"minimum\"}]}}") == [90, 20, 20]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3900,\"employerRiskClass\":\"minimum\"}]}}") == [351, 78, 78]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":15600,\"employerRiskClass\":\"minimum\"}]}}") == [702, 312, 312]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":50000,\"employerRiskClass\":\"minimum\"}]}}") == [702, 312, 1000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000,\"employerRiskClass\":\"minimum\"}]}}") == [702, 312, 60000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000}]}}") == [20, 20]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":7800}]}}") == [156, 156]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":31200}]}}") == [312, 624]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":50000}]}}") == [312, 1000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000}]}}") == [312, 60000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000}]}}") == [20, 20]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":50000}]}}") == [312, 1000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000}]}}") == [312, 60000]
#guard (notes26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}") == []
#guard (notes26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}")).length == 0

end VeGlobal.F3Wages15
