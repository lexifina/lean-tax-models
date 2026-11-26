import TaxKernel.Global2

/-!
# PG 1: Excise duty (petroleum) (5121), generated (2026-11-23)

Kind `per_unit`, input `basket`. 2026 National Budget Vol. 1 ch. 5 (measures 5.3.1, 5.3.2) and PwC WTS PNG (23.9.2026).
2025: Excise Tariff Act Schedule 1 as in force 2025: diesel K0.23 and petrol K0.63 per litre (2026 Budget measure 5.3.2 gives the rate replaced)
2026: 2026 National Budget measure 5.3.2: diesel excise K0.23 -> K0.29 per litre from 1.1.2026, petrol stays K0.63 (the complete list of 2026 revenue measures)
Parameters:
* diesel excise per litre: 0.23 (2025) -> 0.29 (2026, from 2026-01-01); Excise Tariff Act 1956 (Ch. 107) Schedule 1 (2026 Budget measure 5.3.2)
* petrol excise per litre: 0.63 (2025) -> 0.63 (2026); Excise Tariff Act 1956 (Ch. 107) Schedule 1

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace PgGlobal.F1Excise1
open TaxKernel TaxKernel.Global

def name : String := "5121 Excise duty (petroleum) (F1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def rules25 : List ExciseRule :=
  [{ good := .diesel, name := "Excise duty (diesel)", perUnitNum := 23, perUnitDen := 100, statute := "Excise Tariff Act 1956 (Ch. 107) Schedule 1: diesel K0.23 per litre" },
   { good := .petrol, name := "Excise duty (petrol)", perUnitNum := 63, perUnitDen := 100, statute := "Excise Tariff Act 1956 (Ch. 107) Schedule 1: petrol K0.63 per litre" }]

def rules26 : List ExciseRule :=
  [{ good := .diesel, name := "Excise duty (diesel)", perUnitNum := 29, perUnitDen := 100, statute := "Excise Tariff Act 1956 (Ch. 107) Schedule 1 as amended by the 2026 Budget (measure 5.3.2): diesel K0.29 per litre from 1.1.2026" },
   { good := .petrol, name := "Excise duty (petrol)", perUnitNum := 63, perUnitDen := 100, statute := "Excise Tariff Act 1956 (Ch. 107) Schedule 1: petrol K0.63 per litre" }]

/-- A line with neither an amount nor a quantity buys nothing. -/
def empty (s : Spend) : Bool := decide (s.amount ≤ 0) && decide (s.quantity ≤ 0)

/-- The input a rule reads that the line does not give (`none`: computed). -/
def lacks (e : ExciseRule) (s : Spend) (x : SpendX) : Option String :=
  if (e.perUnitNum != 0 || e.minNum != 0 || (e.perKgNum != 0 && e.mgPerUnit != 0)) && decide (s.quantity ≤ 0) then some "quantity"
  else if e.onPureAlcohol && decide (s.abvBp ≤ 0) then some "abvBp"
  else if e.perKgNum != 0 && e.mgPerUnit == 0 && decide (x.massG < 0) then some "massG"
  else none

def charges (rules : List ExciseRule) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    (rules.filter fun e => e.appliesTo g.year s x && !empty s && (lacks e s x).isNone).map (·.toCharge g.year s x)

def lacking (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  ((consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    (rules.filter fun e => e.appliesTo g.year s x && !empty s).filterMap fun e =>
      (lacks e s x).map fun k => "5121 " ++ e.name ++ ": not computed: input absent (\"consumption\"[" ++ toString i ++ "].\"" ++ k ++ "\")").eraseDups

def notesOf (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g
  ++ (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .cigarettes || s.good == .tobaccoOther) then ["5121 Excise duty (petroleum): the excise on alcohol and tobacco (Schedule 1, indexed twice a year; rates not read) is not modelled"] else [])

def family25 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules25 g }
def family26 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules26 g }
def notes25 (g : CanonGlobal) : List String := notesOf rules25 g
def notes26 (g : CanonGlobal) : List String := notesOf rules26 g

#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":100000,\"quantity\":10000}]}") == [2]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":100000,\"quantity\":10000}]}") == [6]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":100000,\"quantity\":0}]}") == []
#guard (notes25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":100000,\"quantity\":0}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":100000,\"quantity\":10000}]}") == [2]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":100000,\"quantity\":10000}]}") == [6]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":100000,\"quantity\":0}]}") == []
#guard (notes26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":100000,\"quantity\":0}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end PgGlobal.F1Excise1
