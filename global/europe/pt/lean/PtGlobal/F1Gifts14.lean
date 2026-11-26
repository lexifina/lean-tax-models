import TaxKernel.Global2

/-!
# PT 14: Imposto do Selo sobre transmissões gratuitas (verba 1.2) (4300), generated (2026-11-23)

Kind `by_relation_table`, input `transfers`. PwC Portugal individual other taxes, 3.10.2026.
2025: free acquisitions by individuals (inheritances, gifts) bear stamp tax at 10 % (TGIS verba 1.2), the spouse, descendants and ascendants exempt (PwC Portugal individual other taxes, 3.10.2026, "as in 2025")
2026: TGIS verba 1.2 10 %, spouse, descendants and ascendants exempt, unchanged in 2026 (PwC Portugal individual other taxes 3.10.2026)
Parameters:
* stamp tax on gratuitous acquisitions (verba 1.2): family exempt: None (2025) -> None (2026); Código do Imposto do Selo art. 6 e)
* stamp tax on gratuitous acquisitions (verba 1.2): 10 (2025) -> 10 (2026); Código do Imposto do Selo, TGIS verba 1.2
* Imposto do Selo (verba 1.2): None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace PtGlobal.F1Gifts14
open TaxKernel TaxKernel.Global

def name : String := "4300 Imposto do Selo sobre transmissões gratuitas (verba 1.2) (F1)"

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

def classes25 : List Cls :=
  [{ rels := [.spouse, .child, .grandchild, .parent], kinds := [.inheritance, .gift], tax := "Imposto do Selo (verba 1.2)", statute := "Código do Imposto do Selo art. 6 e): the spouse, descendants and ascendants are exempt" },
   { rels := [.sibling, .nieceNephew, .otherRelative, .unrelated], kinds := [.inheritance, .gift], tax := "Imposto do Selo (verba 1.2)", rate := some { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Código do Imposto do Selo, TGIS verba 1.2 (10 %) and art. 6 e) (spouse, descendants and ascendants exempt): 10 % of the value received (PwC 3.10.2026)" },
   { rels := [.charity], kinds := [.inheritance, .gift], tax := "Imposto do Selo (verba 1.2)", unpriced := some "a non-profit recipient is a legal person, outside verba 1.2 (its own regime not read)", statute := "Código do Imposto do Selo, TGIS verba 1.2 (10 %) and art. 6 e) (spouse, descendants and ascendants exempt)" }]

def classes26 : List Cls :=
  [{ rels := [.spouse, .child, .grandchild, .parent], kinds := [.inheritance, .gift], tax := "Imposto do Selo (verba 1.2)", statute := "Código do Imposto do Selo art. 6 e): the spouse, descendants and ascendants are exempt" },
   { rels := [.sibling, .nieceNephew, .otherRelative, .unrelated], kinds := [.inheritance, .gift], tax := "Imposto do Selo (verba 1.2)", rate := some { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Código do Imposto do Selo, TGIS verba 1.2 (10 %) and art. 6 e) (spouse, descendants and ascendants exempt): 10 % of the value received (PwC 3.10.2026)" },
   { rels := [.charity], kinds := [.inheritance, .gift], tax := "Imposto do Selo (verba 1.2)", unpriced := some "a non-profit recipient is a legal person, outside verba 1.2 (its own regime not read)", statute := "Código do Imposto do Selo, TGIS verba 1.2 (10 %) and art. 6 e) (spouse, descendants and ascendants exempt)" }]

def classOf (cs : List Cls) (t : Transfer) : Option Cls := cs.find? fun c => c.rels.contains t.relation && c.kinds.contains t.kind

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
  ++ (if !g.transfers.isEmpty then ["4300 Imposto do Selo sobre transmissões gratuitas (verba 1.2): the 0,8 % stamp tax on real estate received (verba 1.1) and the exemption of an unmarried partner are not modelled"] else [])

def family25 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == []
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}") == []
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"sibling\"}]}") == [100000]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"sibling\"}]}") == [100000]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"sibling\"}]}") == [100000]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"sibling\"}]}") == [100000]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end PtGlobal.F1Gifts14
