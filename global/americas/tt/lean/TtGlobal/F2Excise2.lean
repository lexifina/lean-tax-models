import TaxKernel.Global2

/-!
# TT 2: Excise duties (alcohol, tobacco, petroleum) (5121), generated (2026-11-23)

Kind `per_unit`, input `basket`. (budget statement 2026, official; enacting instrument not read).
2025: duty on rum and spirits TTD 79.25 per litre of alcohol and on cigarettes TTD 5.26 per pack of 20 to 13.10.2025, doubled to 158.50 and 10.52 with immediate effect from 14.10.2025 (Budget statement 13.10.2025)
2026: TTD 158.50 per litre of alcohol and TTD 10.52 per pack of 20 all year (Budget 2026 amounts)
Parameters:
* Duty on rum and spirits: windows (2025) -> 158.50 (2026, from 2026-01-01); 
* Duty on cigarettes: windows (2025) -> 0.526 (2026, from 2026-01-01); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace TtGlobal.F2Excise2
open TaxKernel TaxKernel.Global

def name : String := "5121 Excise duties (alcohol, tobacco, petroleum) (F2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def rules25 : List ExciseRule :=
  [{ good := .spirits, name := "Duty on rum and spirits", perUnitNum := 317, perUnitDen := 4, onPureAlcohol := true, validTo := "2025-10-14", statute := "Customs Act Chap. 78:01 First Schedule: rum and spirits TTD 79.25 per litre of alcohol to 13.10.2025, 158.50 from 14.10.2025 (Budget 2026 (Provisional Collection / Finance Act 2025, not read): budget statement 13.10.2025, immediate effect) (to 2025-10-14)" },
   { good := .spirits, name := "Duty on rum and spirits", perUnitNum := 317, perUnitDen := 2, onPureAlcohol := true, validFrom := "2025-10-14", statute := "Customs Act Chap. 78:01 First Schedule: rum and spirits TTD 79.25 per litre of alcohol to 13.10.2025, 158.50 from 14.10.2025 (Budget 2026 (Provisional Collection / Finance Act 2025, not read): budget statement 13.10.2025, immediate effect) (from 2025-10-14)" },
   { good := .cigarettes, name := "Duty on cigarettes", perUnitNum := 263, perUnitDen := 1000, validTo := "2025-10-14", statute := "Customs Act Chap. 78:01 First Schedule: cigarettes TTD 5.26 per pack of 20 to 13.10.2025, 10.52 from 14.10.2025 (Budget 2026 (Provisional Collection / Finance Act 2025, not read): budget statement 13.10.2025, immediate effect) (to 2025-10-14)" },
   { good := .cigarettes, name := "Duty on cigarettes", perUnitNum := 263, perUnitDen := 500, validFrom := "2025-10-14", statute := "Customs Act Chap. 78:01 First Schedule: cigarettes TTD 5.26 per pack of 20 to 13.10.2025, 10.52 from 14.10.2025 (Budget 2026 (Provisional Collection / Finance Act 2025, not read): budget statement 13.10.2025, immediate effect) (from 2025-10-14)" }]

def rules26 : List ExciseRule :=
  [{ good := .spirits, name := "Duty on rum and spirits", perUnitNum := 317, perUnitDen := 2, onPureAlcohol := true, statute := "Customs Act Chap. 78:01 First Schedule: rum and spirits TTD 158.50 per litre of alcohol (Budget 2026 (Provisional Collection / Finance Act 2025, not read): budget statement 13.10.2025, immediate effect)" },
   { good := .cigarettes, name := "Duty on cigarettes", perUnitNum := 263, perUnitDen := 500, statute := "Customs Act Chap. 78:01 First Schedule: cigarettes TTD 10.52 per pack of 20 (Budget 2026 (Provisional Collection / Finance Act 2025, not read): budget statement 13.10.2025, immediate effect)" }]

/-- A line with neither an amount nor a quantity buys nothing. -/
def empty (s : Spend) : Bool := decide (s.amount ≤ 0) && decide (s.quantity ≤ 0)

/-- The input a rule reads that the line does not give (`none`: computed). -/
def lacks (e : ExciseRule) (s : Spend) (x : SpendX) : Option String :=
  if (e.perUnitNum != 0 || e.minNum != 0 || (e.perKgNum != 0 && e.mgPerUnit != 0)) && decide (s.quantity ≤ 0) then some "quantity"
  else if e.onPureAlcohol && decide (s.abvBp ≤ 0) then some "abvBp"
  else if e.perKgNum != 0 && e.mgPerUnit == 0 && decide (x.massG < 0) then some "massG"
  else none

/-- Sub-categories with rules of their own: a rule without a sub does not take their lines. -/
def excl : List (Good × String) := []

def sel (rules : List ExciseRule) (g : CanonGlobal) (s : Spend) (x : SpendX) : List ExciseRule :=
  (rules.filter fun e => e.appliesTo g.year s x && !empty s && (e.sub != "" || !(excl.contains (s.good, x.sub))))

/-- A line of such a sub-category that no rule takes (its strength is not in the table): listed, never charged. -/
def unmatched (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    if excl.contains (s.good, x.sub) && !empty s && (sel rules g s x).isEmpty then
      some ("5121 Excise duties (alcohol, tobacco, petroleum): not computed: " ++ "\"consumption\"[" ++ toString i ++ "] (" ++ x.sub ++ ", " ++ toString s.abvBp ++ " bp vol): strength not in the table")
    else none

def charges (rules : List ExciseRule) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    ((sel rules g s x).filter fun e => (lacks e s x).isNone).map (·.toCharge g.year s x)

def lacking (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  ((consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    (sel rules g s x).filterMap fun e =>
      (lacks e s x).map fun k => "5121 " ++ e.name ++ ": not computed: input absent (\"consumption\"[" ++ toString i ++ "].\"" ++ k ++ "\")").eraseDups

def notesOf25 (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g ++ unmatched rules g
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["5121 Excise duties (alcohol, tobacco, petroleum): beer: the duty is charged by gravity (TTD 5.14 to 13.10.2025, 10.28 from 14.10.2025; the unit is not settled): not computed"] else [])

def notesOf26 (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g ++ unmatched rules g
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["5121 Excise duties (alcohol, tobacco, petroleum): beer: the duty is charged by gravity (TTD 5.14 to 13.10.2025, 10.28 from 14.10.2025; the unit is not settled): not computed"] else [])

def family25 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules25 g }
def family26 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules26 g }
def notes25 (g : CanonGlobal) : List String := notesOf25 rules25 g
def notes26 (g : CanonGlobal) : List String := notesOf26 rules26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":4000}]}") == [31700]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [263]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-10-14\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":4000}]}") == [63400]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-10-14\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [526]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-10-14\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"abvBp\":4000}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-10-14\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"abvBp\":4000}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-10-14\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-10-14\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":4000}]}") == [63400]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [526]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"abvBp\":4000}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"abvBp\":4000}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end TtGlobal.F2Excise2
