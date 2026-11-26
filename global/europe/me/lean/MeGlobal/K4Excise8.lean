import TaxKernel.Global2

/-!
# ME 8: Porez na kafu (coffee tax) (6000), generated (2026-11-23)

Kind `per_unit`, input `basket`. Zakon o porezu na kafu, Sluzbeni list CG, clan 5; not amended 2024-26.
2025: Zakon o porezu na kafu (2015) clan 5: per kg net weight unroasted coffee EUR 1.00, roasted EUR 0.80, husks EUR 1.00, extracts EUR 1.30; EUR 2.50 per kg of coffee contained in finished products
2026: unchanged in 2026: not amended 2024-26 (R19 screen of all laws to Sluzbeni list 27.10.2026; PwC 7.8.2026 states the same rates)
Parameters:
* unroasted coffee per kg net weight (EUR): 1.00 (2025) -> 1.00 (2026); Zakon o porezu na kafu (2015), clan 5
* roasted coffee per kg net weight (EUR): 0.80 (2025) -> 0.80 (2026); Zakon o porezu na kafu (2015), clan 5
* coffee husks per kg net weight (EUR): 1.00 (2025) -> 1.00 (2026); Zakon o porezu na kafu (2015), clan 5
* coffee extracts per kg net weight (EUR): 1.30 (2025) -> 1.30 (2026); Zakon o porezu na kafu (2015), clan 5
* finished products per kg of coffee contained (EUR): 2.50 (2025) -> 2.50 (2026); Zakon o porezu na kafu (2015), clan 5

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MeGlobal.K4Excise8
open TaxKernel TaxKernel.Global

def name : String := "6000 Porez na kafu (coffee tax) (W1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def rules25 : List ExciseRule :=
  [{ good := .food, name := "Porez na kafu: nepržena kafa", sub := "coffeeGreen", perKgNum := 1, perKgDen := 1, statute := "Zakon o porezu na kafu (2015), clan 5: EUR 1.00 per kg" },
   { good := .food, name := "Porez na kafu: pržena kafa", sub := "coffeeRoasted", perKgNum := 4, perKgDen := 5, statute := "Zakon o porezu na kafu (2015), clan 5: EUR 0.80 per kg" },
   { good := .food, name := "Porez na kafu: ljuske", sub := "coffeeHusks", perKgNum := 1, perKgDen := 1, statute := "Zakon o porezu na kafu (2015), clan 5: EUR 1.00 per kg" },
   { good := .food, name := "Porez na kafu: ekstrakti", sub := "coffeeExtract", perKgNum := 13, perKgDen := 10, statute := "Zakon o porezu na kafu (2015), clan 5: EUR 1.30 per kg" },
   { good := .food, name := "Porez na kafu: gotovi proizvodi", sub := "coffeeProducts", perKgNum := 5, perKgDen := 2, statute := "Zakon o porezu na kafu (2015), clan 5: EUR 2.50 per kg" }]

def rules26 : List ExciseRule :=
  [{ good := .food, name := "Porez na kafu: nepržena kafa", sub := "coffeeGreen", perKgNum := 1, perKgDen := 1, statute := "Zakon o porezu na kafu (2015), clan 5: EUR 1.00 per kg" },
   { good := .food, name := "Porez na kafu: pržena kafa", sub := "coffeeRoasted", perKgNum := 4, perKgDen := 5, statute := "Zakon o porezu na kafu (2015), clan 5: EUR 0.80 per kg" },
   { good := .food, name := "Porez na kafu: ljuske", sub := "coffeeHusks", perKgNum := 1, perKgDen := 1, statute := "Zakon o porezu na kafu (2015), clan 5: EUR 1.00 per kg" },
   { good := .food, name := "Porez na kafu: ekstrakti", sub := "coffeeExtract", perKgNum := 13, perKgDen := 10, statute := "Zakon o porezu na kafu (2015), clan 5: EUR 1.30 per kg" },
   { good := .food, name := "Porez na kafu: gotovi proizvodi", sub := "coffeeProducts", perKgNum := 5, perKgDen := 2, statute := "Zakon o porezu na kafu (2015), clan 5: EUR 2.50 per kg" }]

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
      some ("6000 Porez na kafu (coffee tax): not computed: " ++ "\"consumption\"[" ++ toString i ++ "] (" ++ x.sub ++ ", " ++ toString s.abvBp ++ " bp vol): strength not in the table")
    else none

def charges (rules : List ExciseRule) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    ((sel rules g s x).filter fun e => (lacks e s x).isNone).map (fun e => { e.toCharge g.year s x with oecd := .other })

def lacking (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  ((consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    (sel rules g s x).filterMap fun e =>
      (lacks e s x).map fun k => "6000 " ++ e.name ++ ": not computed: input absent (\"consumption\"[" ++ toString i ++ "].\"" ++ k ++ "\")").eraseDups

def notesOf25 (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g ++ unmatched rules g

def notesOf26 (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g ++ unmatched rules g

def family25 : Family := { name := name, covers := [.other], run := fun _ g _ => charges rules25 g }
def family26 : Family := { name := name, covers := [.other], run := fun _ g _ => charges rules26 g }
def notes25 (g : CanonGlobal) : List String := notesOf25 rules25 g
def notes26 (g : CanonGlobal) : List String := notesOf26 rules26 g

#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"coffeeGreen\",\"amount\":1000000,\"quantity\":1000,\"massG\":10000}]}") == [10]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"coffeeRoasted\",\"amount\":1000000,\"quantity\":1000,\"massG\":10000}]}") == [8]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"coffeeHusks\",\"amount\":1000000,\"quantity\":1000,\"massG\":10000}]}") == [10]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"coffeeExtract\",\"amount\":1000000,\"quantity\":1000,\"massG\":10000}]}") == [13]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"coffeeProducts\",\"amount\":1000000,\"quantity\":1000,\"massG\":10000}]}") == [25]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"coffeeGreen\",\"amount\":1000000,\"quantity\":0}]}") == []
#guard (notes25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"coffeeGreen\",\"amount\":1000000,\"quantity\":0}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"coffeeGreen\",\"amount\":1000000,\"quantity\":1000,\"massG\":10000}]}") == [10]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"coffeeRoasted\",\"amount\":1000000,\"quantity\":1000,\"massG\":10000}]}") == [8]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"coffeeHusks\",\"amount\":1000000,\"quantity\":1000,\"massG\":10000}]}") == [10]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"coffeeExtract\",\"amount\":1000000,\"quantity\":1000,\"massG\":10000}]}") == [13]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"coffeeProducts\",\"amount\":1000000,\"quantity\":1000,\"massG\":10000}]}") == [25]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"coffeeGreen\",\"amount\":1000000,\"quantity\":0}]}") == []
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"coffeeGreen\",\"amount\":1000000,\"quantity\":0}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end MeGlobal.K4Excise8
