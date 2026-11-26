import TaxKernel.Global2

/-!
# MC 10: Inheritance and gift tax (4300), generated (2026-11-23)

Kind `by_relation_table`, input `transfers`.
2025: Inheritance and gift duties on property situated in Monaco, whatever the domicile of the deceased or donor (Government of Monaco Mon Service Public inheritance page captured 15.10.2025, last updated 07/03/2023, and as served 23.11.2026, last updated 30/07/2026; same table): rate by the heir's relationship, on the share received, no allowance stated: 0 % direct line and spouses, 8 % brothers and sisters, 10 % uncles, aunts, nephews and nieces, 13 % other relatives, 16 % unrelated persons. Gifts follow the same tariff (Tax in Monaco page: tax on inheritance and gifts).
2026: Inheritance and gift duties on property situated in Monaco, whatever the domicile of the deceased or donor (Government of Monaco Mon Service Public inheritance page captured 15.10.2025, last updated 07/03/2023, and as served 23.11.2026, last updated 30/07/2026; same table): rate by the heir's relationship, on the share received, no allowance stated: 0 % direct line and spouses, 8 % brothers and sisters, 10 % uncles, aunts, nephews and nieces, 13 % other relatives, 16 % unrelated persons. Gifts follow the same tariff (Tax in Monaco page: tax on inheritance and gifts).
Parameters:
* inheritance and gift duty by relation (share received): 0 (2025) -> 0 (2026); Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public
* inheritance and gift duty by relation (share received): 0 (2025) -> 0 (2026); Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public
* inheritance and gift duty by relation (share received): 0 (2025) -> 0 (2026); Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public
* inheritance and gift duty by relation (share received): 8 (2025) -> 8 (2026); Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public
* inheritance and gift duty by relation (share received): 10 (2025) -> 10 (2026); Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public
* inheritance and gift duty by relation (share received): 13 (2025) -> 13 (2026); Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public
* inheritance and gift duty by relation (share received): 16 (2025) -> 16 (2026); Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public
* unpriced: inheritance grandchild, charity: None (2025) -> None (2026); 
* unpriced: gift grandchild, charity: None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace McGlobal.F2Gifts10
open TaxKernel TaxKernel.Global

def name : String := "4300 Inheritance and gift tax (F2)"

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
  [{ rels := [.child], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{}], rateDen := 1 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.parent], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{}], rateDen := 1 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.spouse], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{}], rateDen := 1 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.sibling], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{ rateNum := 2 }], rateDen := 25 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.nieceNephew], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.otherRelative], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{ rateNum := 13 }], rateDen := 100 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.unrelated], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{ rateNum := 4 }], rateDen := 25 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.grandchild, .charity], kinds := [.inheritance], tax := "Inheritance and gift tax", unpriced := some "the rate for this recipient (grandchild, charity) is not in the research", statute := "" },
   { rels := [.grandchild, .charity], kinds := [.gift], tax := "Inheritance and gift tax", unpriced := some "the rate for this recipient (grandchild, charity) is not in the research", statute := "" }]

def classes26 : List Cls :=
  [{ rels := [.child], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{}], rateDen := 1 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.parent], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{}], rateDen := 1 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.spouse], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{}], rateDen := 1 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.sibling], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{ rateNum := 2 }], rateDen := 25 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.nieceNephew], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.otherRelative], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{ rateNum := 13 }], rateDen := 100 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.unrelated], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{ rateNum := 4 }], rateDen := 25 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.grandchild, .charity], kinds := [.inheritance], tax := "Inheritance and gift tax", unpriced := some "the rate for this recipient (grandchild, charity) is not in the research", statute := "" },
   { rels := [.grandchild, .charity], kinds := [.gift], tax := "Inheritance and gift tax", unpriced := some "the rate for this recipient (grandchild, charity) is not in the research", statute := "" }]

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

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"child\"}]}") == [0]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"child\"}]}") == [0]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"parent\"}]}") == [0]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"parent\"}]}") == [0]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [0]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [0]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"sibling\"}]}") == [80000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"sibling\"}]}") == [80000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"nieceNephew\"}]}") == [100000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"nieceNephew\"}]}") == [100000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"otherRelative\"}]}") == [130000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"otherRelative\"}]}") == [130000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"unrelated\"}]}") == [160000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"unrelated\"}]}") == [160000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"grandchild\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"child\"}]}") == [0]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"child\"}]}") == [0]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"parent\"}]}") == [0]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"parent\"}]}") == [0]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [0]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [0]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"sibling\"}]}") == [80000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"sibling\"}]}") == [80000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"nieceNephew\"}]}") == [100000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"nieceNephew\"}]}") == [100000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"otherRelative\"}]}") == [130000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"otherRelative\"}]}") == [130000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"unrelated\"}]}") == [160000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"unrelated\"}]}") == [160000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"grandchild\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end McGlobal.F2Gifts10
