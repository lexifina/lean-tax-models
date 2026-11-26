import TaxKernel.Global2

/-!
# CA 22: Estate administration tax (Ontario) (4300), generated (2026-11-23)

Kind `brackets_on_base`, input `estate`. (2026-11-23 RW2).
2025: RW2: Estate Administration Tax Act, 1998 (Ontario) s. 2 (6): $15 for each $1,000 or part by which the estate exceeds $50,000; nil when the estate is $50,000 or less; consolidation from 16.5.2024 unchanged through 2025 and 2026.
2026: RW2: Estate Administration Tax Act, 1998 (Ontario) s. 2 (6): $15 for each $1,000 or part by which the estate exceeds $50,000; nil when the estate is $50,000 or less; consolidation from 16.5.2024 unchanged through 2025 and 2026.
Parameters:
* estate administration tax: {'nil': 50000, 'unit': 1000, 'rate': 15} (2025) -> {'nil': 50000, 'unit': 1000, 'rate': 15} (2026); Estate Administration Tax Act, 1998 s. 2 (6)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace CaGlobal.Y2Estate22
open TaxKernel TaxKernel.Global

def name : String := "4300 Estate administration tax (Ontario) (Y2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

/-- The estate: the sum of the line's inheritance transfers (`none`: no inheritance transfer). -/
def estateOf (g : CanonGlobal) : Option Int :=
  let ts := g.transfers.filter (fun t => t.kind == .inheritance)
  if ts.isEmpty then none else some (isum (ts.map (·.statutoryValue)))

def mk (nil unit rate : Int) (st : String) : Family :=
  { name := name, covers := [.estate],
    run := fun _ g _ =>
      match estateOf g with
      | none => []
      | some e => [charge .estate "Estate administration tax (Ontario)" e (fun e => pos (e - nil)) (fun x => rate * ((x + unit - 1) / unit)) (event := "estate") (statute := st)] }

def family25 : Family := mk 50000 1000 15 "Estate Administration Tax Act, 1998 (Ontario) s. 2 (6): $15 for each $1,000 or part thereof by which the value of the estate exceeds $50,000 (s. 2 (1) (b): none when the estate is $50,000 or less)"
def family26 : Family := mk 50000 1000 15 "Estate Administration Tax Act, 1998 (Ontario) s. 2 (6): $15 for each $1,000 or part thereof by which the value of the estate exceeds $50,000 (s. 2 (1) (b): none when the estate is $50,000 or less)"

def notesOf (g : CanonGlobal) : List String :=
  match estateOf g with
  | none => ["4300 Estate administration tax (Ontario): not computed: input absent (\"transfers\" of kind inheritance)"]
  | some _ => ["4300 Estate administration tax (Ontario): the estate is read as the sum of the inheritance transfers (statutory values); debts and the part passing outside the estate are not separated"]
def notes25 (g : CanonGlobal) : List String := notesOf g
def notes26 (g : CanonGlobal) : List String := notesOf g

#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":30000,\"relation\":\"child\"}]}") == [0]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":50000,\"relation\":\"child\"}]}") == [0]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":50001,\"relation\":\"child\"}]}") == [15]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":100000,\"relation\":\"child\"}]}") == [750]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":600000,\"relation\":\"child\"},{\"kind\":\"inheritance\",\"value\":400000,\"relation\":\"child\"}]}") == [14250]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"child\"}]}") == [14250]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"child\"}]}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard (notes25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":100000,\"relation\":\"child\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":30000,\"relation\":\"child\"}]}") == [0]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":50000,\"relation\":\"child\"}]}") == [0]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":50001,\"relation\":\"child\"}]}") == [15]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":100000,\"relation\":\"child\"}]}") == [750]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":600000,\"relation\":\"child\"},{\"kind\":\"inheritance\",\"value\":400000,\"relation\":\"child\"}]}") == [14250]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"child\"}]}") == [14250]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"child\"}]}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":100000,\"relation\":\"child\"}]}")).length ≥ 1

end CaGlobal.Y2Estate22
