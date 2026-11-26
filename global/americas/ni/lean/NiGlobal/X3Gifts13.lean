import TaxKernel.Global2

/-!
# NI 13: Inheritance, gift and wealth taxes (4300), generated (2026-11-23)

Kind `flat_on_base`, input `transfers`. (2026-11-23 RF).
2025: EY Worldwide Personal Tax and Immigration Guide, Nicaragua chapter, the 2024 edition and the 2025-26 edition (March 2026) carry the same sentence: gifts or inheritances from Nicaraguan sources are treated as capital gains and taxed at a flat 15 %. So no separate inheritance or wealth tax: 15 % flat on the value received, both years. OECD heading 4300 revenue is nil for 2022-2024 (separate heading; the 15 % is booked in income tax).
2026: EY Worldwide Personal Tax and Immigration Guide, Nicaragua chapter, the 2024 edition and the 2025-26 edition (March 2026) carry the same sentence: gifts or inheritances from Nicaraguan sources are treated as capital gains and taxed at a flat 15 %. So no separate inheritance or wealth tax: 15 % flat on the value received, both years. OECD heading 4300 revenue is nil for 2022-2024 (separate heading; the 15 % is booked in income tax).
Parameters:
* inheritance and gift received (Nicaraguan-source), flat rate as capital gain: 15 (2025) -> 15 (2026); EY PIT guide Nicaragua, Inheritance and gift taxes

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace NiGlobal.X3Gifts13
open TaxKernel TaxKernel.Global

def name : String := "4300 Inheritance, gift and wealth taxes (X3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

/-- A class of recipients: the relations and kinds it covers, the base (the statutory value, or with `real` only the
immovable-property part, API.md §4e.1 TransferX), an exempt amount taken off, the rate table (`none`: exempt), or a case
not priced (listed). -/
structure Cls where
  rels : List Relation
  kinds : List TransferKind := [.inheritance, .gift]
  tax : String
  real : Bool := false
  exempt : Int := 0
  rate : Option PropRate := none
  unpriced : Option String := none
  statute : String := ""
  minAge : Nat := 0
  maxAge : Nat := 1000

def classes25 : List Cls :=
  [{ rels := [.spouse, .child, .grandchild, .parent, .sibling, .nieceNephew, .otherRelative, .unrelated, .charity], kinds := [.inheritance, .gift], tax := "Inheritance, gift and wealth taxes", rate := some { bands := [{ rateNum := 3 }], rateDen := 20 }, statute := "EY PIT guide Nicaragua, Inheritance and gift taxes" }]

def classes26 : List Cls :=
  [{ rels := [.spouse, .child, .grandchild, .parent, .sibling, .nieceNephew, .otherRelative, .unrelated, .charity], kinds := [.inheritance, .gift], tax := "Inheritance, gift and wealth taxes", rate := some { bands := [{ rateNum := 3 }], rateDen := 20 }, statute := "EY PIT guide Nicaragua, Inheritance and gift taxes" }]

def classOf (cs : List Cls) (t : Transfer) : Option Cls :=
  cs.find? fun c => c.rels.contains t.relation && c.kinds.contains t.kind && decide (c.minAge ≤ t.recipientAge) && decide (t.recipientAge ≤ c.maxAge)

def base (c : Cls) (t : Transfer) (x : TransferX) : Option Int := if c.real then realPropertyPart t x else some (pos t.statutoryValue)

def chargeOf (c : Cls) (t : Transfer) (x : TransferX) (i : Nat) : Option Charge :=
  match c.unpriced, c.rate, base c t x with
  | none, some r, some b =>
    some (charge .estate c.tax b (fun v => pos (v - c.exempt)) (fun v => r.due v)
      (event := (if t.kind == .gift then "gift " else "inheritance ") ++ toString (i + 1)) (statute := c.statute))
  | _, _, _ => none

def charges (cs : List Cls) (g : CanonGlobal) : List Charge :=
  (transfersX g).zipIdx.filterMap fun ((t, x), i) => (classOf cs t).bind fun c => chargeOf c t x i

def noteOf (c : Cls) (t : Transfer) (x : TransferX) (i : Nat) : Option String :=
  match c.unpriced with
  | some why => some ("4300 " ++ c.tax ++ ": transfer " ++ toString (i + 1) ++ ": not computed: " ++ why)
  | none => if c.rate.isSome && (base c t x).isNone then
      some ("4300 " ++ c.tax ++ ": transfer " ++ toString (i + 1) ++ ": not computed: input absent (\"transfers\"[" ++ toString i ++ "].\"assetKind\")")
    else none

def notesOf (cs : List Cls) (g : CanonGlobal) : List String :=
  ((transfersX g).zipIdx.filterMap fun ((t, x), i) => (classOf cs t).bind fun c => noteOf c t x i).eraseDups

def family25 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [150000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [150000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [150000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [150000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end NiGlobal.X3Gifts13
