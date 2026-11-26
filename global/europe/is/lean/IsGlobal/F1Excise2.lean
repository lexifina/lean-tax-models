import TaxKernel.Global2

/-!
# IS 2: Vörugjald og kolefnisgjald á eldsneyti (5121), generated (2026-11-23)

Kind `per_unit`, input `basket`. PwC Iceland corporate other taxes, last reviewed 22.6.2026 (table of 2025 and 2026 ISK per litre).
2025: PwC Iceland, corporate other taxes (22.6.2026), the 2025 column: general excise on petrol 34.55, special excise on petrol 55.65, oil tax on diesel 77.30, carbon tax on petrol 18.60 and on gas and diesel oil 21.40 ISK per litre
2026: PwC Iceland (22.6.2026): from 1.1.2026 the general and special excise on petrol and the oil tax are abolished (replaced by a per-km road-use charge) and the carbon tax is 24.25 ISK per litre of petrol and 28.30 of gas and diesel oil
Parameters:
* general excise on petrol (ISK/l): 34.55 (2025) -> None (2026, from 2026-01-01); Lög nr. 29/1993 um vörugjald af ökutækjum, eldsneyti o.fl.
* special excise on petrol (ISK/l): 55.65 (2025) -> None (2026, from 2026-01-01); Lög nr. 29/1993 um vörugjald af ökutækjum, eldsneyti o.fl.
* oil tax on diesel (ISK/l): 77.30 (2025) -> None (2026, from 2026-01-01); Lög nr. 87/2004 um olíugjald
* carbon tax on petrol (ISK/l): 18.60 (2025) -> 24.25 (2026, from 2026-01-01); Lög nr. 129/2009 um umhverfis- og auðlindaskatta (kolefnisgjald)
* carbon tax on gas and diesel oil (ISK/l): 21.40 (2025) -> 28.30 (2026, from 2026-01-01); Lög nr. 129/2009 um umhverfis- og auðlindaskatta (kolefnisgjald)
* carbon tax on gas and diesel oil (ISK/l): 21.40 (2025) -> 28.30 (2026, from 2026-01-01); Lög nr. 129/2009 um umhverfis- og auðlindaskatta (kolefnisgjald)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace IsGlobal.F1Excise2
open TaxKernel TaxKernel.Global

def name : String := "5121 Vörugjald og kolefnisgjald á eldsneyti (F1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def rules25 : List ExciseRule :=
  [{ good := .petrol, name := "Almennt vörugjald af bensíni", perUnitNum := 691, perUnitDen := 20, statute := "Lög nr. 29/1993 um vörugjald af ökutækjum, eldsneyti o.fl.: almennt vörugjald 34.55 ISK per litre (PwC 22.6.2026, 2025 column)" },
   { good := .petrol, name := "Sérstakt vörugjald af bensíni", perUnitNum := 1113, perUnitDen := 20, statute := "Lög nr. 29/1993 um vörugjald af ökutækjum, eldsneyti o.fl.: sérstakt vörugjald 55.65 ISK per litre (PwC 22.6.2026, 2025 column)" },
   { good := .diesel, name := "Olíugjald", perUnitNum := 773, perUnitDen := 10, statute := "Lög nr. 87/2004 um olíugjald: 77.30 ISK per litre (PwC 22.6.2026, 2025 column)" },
   { good := .petrol, name := "Kolefnisgjald", perUnitNum := 93, perUnitDen := 5, statute := "Lög nr. 129/2009 um umhverfis- og auðlindaskatta (kolefnisgjald): petrol 18.60 ISK per litre (PwC 22.6.2026, 2025 column)" },
   { good := .diesel, name := "Kolefnisgjald", perUnitNum := 107, perUnitDen := 5, statute := "Lög nr. 129/2009 um umhverfis- og auðlindaskatta (kolefnisgjald): gas and diesel oil 21.40 ISK per litre (PwC 22.6.2026, 2025 column)" },
   { good := .heatingOil, name := "Kolefnisgjald", perUnitNum := 107, perUnitDen := 5, statute := "Lög nr. 129/2009 um umhverfis- og auðlindaskatta (kolefnisgjald): gas oil 21.40 ISK per litre (PwC 22.6.2026, 2025 column)" }]

def rules26 : List ExciseRule :=
  [{ good := .petrol, name := "Kolefnisgjald", perUnitNum := 97, perUnitDen := 4, statute := "Lög nr. 129/2009 um umhverfis- og auðlindaskatta (kolefnisgjald) as amended for 2026: petrol 24.25 ISK per litre (PwC 22.6.2026)" },
   { good := .diesel, name := "Kolefnisgjald", perUnitNum := 283, perUnitDen := 10, statute := "Lög nr. 129/2009 um umhverfis- og auðlindaskatta (kolefnisgjald) as amended for 2026: gas and diesel oil 28.30 ISK per litre (PwC 22.6.2026)" },
   { good := .heatingOil, name := "Kolefnisgjald", perUnitNum := 283, perUnitDen := 10, statute := "Lög nr. 129/2009 um umhverfis- og auðlindaskatta (kolefnisgjald) as amended for 2026: gas oil 28.30 ISK per litre (PwC 22.6.2026)" }]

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
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits) then ["5121 Vörugjald og kolefnisgjald á eldsneyti: the alcohol and tobacco duties (lög nr. 96/1995 um gjald af áfengi og tóbaki) are not modelled (2025 and 2026 rates not read)"] else [])

def family25 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules25 g }
def family26 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules26 g }
def notes25 (g : CanonGlobal) : List String := notesOf rules25 g
def notes26 (g : CanonGlobal) : List String := notesOf rules26 g

#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":100000,\"quantity\":10000}]}") == [345, 556, 186]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":100000,\"quantity\":10000}]}") == [773, 214]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"heatingOil\",\"amount\":100000,\"quantity\":10000}]}") == [214]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":100000,\"quantity\":0}]}") == []
#guard (notes25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":100000,\"quantity\":0}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":100000,\"quantity\":10000}]}") == [242]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":100000,\"quantity\":10000}]}") == [283]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"heatingOil\",\"amount\":100000,\"quantity\":10000}]}") == [283]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":100000,\"quantity\":0}]}") == []
#guard (notes26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":100000,\"quantity\":0}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end IsGlobal.F1Excise2
