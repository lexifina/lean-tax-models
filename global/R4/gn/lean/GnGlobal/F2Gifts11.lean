import TaxKernel.Global2

/-!
# GN 11: Droits de mutation à titre gratuit (donations, successions) (4300), generated (2026-11-23)

Kind `by_relation_table`, input `transfers`.
2025: Restating's reading in machine-readable form for both years: DGI Precis fiscal 2026 (10.4.2026) s. 5.5.1 gives CGI art. 534-III: direct line and spouses, donation or succession, by slice of the net taxable share: 0 % below GNF 100 m, 5 % to 1 000 m, 10 % to 10 000 m, 20 % above; non-relatives 20 % (donations) and 30 % (successions). 2025: R8 read the LF 2023, 2024 and 2025 texts (OCR) and none amends art. 534, and Loi L/2025/041/CNT art. 2 kept every tax from 1.1.2026 to the LFI 2026, so the same scale applied all 2025. The tax is on each heir or donee's net share.
2026: Restating's reading in machine-readable form for both years: DGI Precis fiscal 2026 (10.4.2026) s. 5.5.1 gives CGI art. 534-III: direct line and spouses, donation or succession, by slice of the net taxable share: 0 % below GNF 100 m, 5 % to 1 000 m, 10 % to 10 000 m, 20 % above; non-relatives 20 % (donations) and 30 % (successions). 2025: R8 read the LF 2023, 2024 and 2025 texts (OCR) and none amends art. 534, and Loi L/2025/041/CNT art. 2 kept every tax from 1.1.2026 to the LFI 2026, so the same scale applied all 2025. The tax is on each heir or donee's net share.
Parameters:
* direct line / spouses scale (slices of the net share, GNF): [[100000000, '0'], [1000000000, '5'], [10000000000, '10'], [-1, '20']] (2025) -> [[100000000, '0'], [1000000000, '5'], [10000000000, '10'], [-1, '20']] (2026); CGI art. 534-III
* non-relatives: 20 (2025) -> 20 (2026); CGI art. 534-III
* non-relatives: 30 (2025) -> 30 (2026); CGI art. 534-III
* unpriced: inheritance grandchild, sibling, nieceNephew, otherRelative, charity: None (2025) -> None (2026); 
* unpriced: gift grandchild, sibling, nieceNephew, otherRelative, charity: None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace GnGlobal.F2Gifts11
open TaxKernel TaxKernel.Global

def name : String := "4300 Droits de mutation à titre gratuit (donations, successions) (F2)"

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
  [{ rels := [.child, .parent, .spouse], kinds := [.inheritance, .gift], tax := "Droits de mutation à titre gratuit (donations, successions)", rate := some { bands := [{ upTo := 100000000 }, { upTo := 1000000000, rateNum := 1 }, { upTo := 10000000000, rateNum := 2 }, { rateNum := 4 }], rateDen := 20 }, statute := "CGI art. 534-III" },
   { rels := [.unrelated], kinds := [.gift], tax := "Droits de mutation à titre gratuit (donations, successions)", rate := some { bands := [{ rateNum := 1 }], rateDen := 5 }, statute := "CGI art. 534-III" },
   { rels := [.unrelated], kinds := [.inheritance], tax := "Droits de mutation à titre gratuit (donations, successions)", rate := some { bands := [{ rateNum := 3 }], rateDen := 10 }, statute := "CGI art. 534-III" },
   { rels := [.grandchild, .sibling, .nieceNephew, .otherRelative, .charity], kinds := [.inheritance], tax := "Droits de mutation à titre gratuit (donations, successions)", unpriced := some "the rate for this recipient (grandchild, sibling, nieceNephew, otherRelative, charity) is not in the research", statute := "" },
   { rels := [.grandchild, .sibling, .nieceNephew, .otherRelative, .charity], kinds := [.gift], tax := "Droits de mutation à titre gratuit (donations, successions)", unpriced := some "the rate for this recipient (grandchild, sibling, nieceNephew, otherRelative, charity) is not in the research", statute := "" }]

def classes26 : List Cls :=
  [{ rels := [.child, .parent, .spouse], kinds := [.inheritance, .gift], tax := "Droits de mutation à titre gratuit (donations, successions)", rate := some { bands := [{ upTo := 100000000 }, { upTo := 1000000000, rateNum := 1 }, { upTo := 10000000000, rateNum := 2 }, { rateNum := 4 }], rateDen := 20 }, statute := "CGI art. 534-III" },
   { rels := [.unrelated], kinds := [.gift], tax := "Droits de mutation à titre gratuit (donations, successions)", rate := some { bands := [{ rateNum := 1 }], rateDen := 5 }, statute := "CGI art. 534-III" },
   { rels := [.unrelated], kinds := [.inheritance], tax := "Droits de mutation à titre gratuit (donations, successions)", rate := some { bands := [{ rateNum := 3 }], rateDen := 10 }, statute := "CGI art. 534-III" },
   { rels := [.grandchild, .sibling, .nieceNephew, .otherRelative, .charity], kinds := [.inheritance], tax := "Droits de mutation à titre gratuit (donations, successions)", unpriced := some "the rate for this recipient (grandchild, sibling, nieceNephew, otherRelative, charity) is not in the research", statute := "" },
   { rels := [.grandchild, .sibling, .nieceNephew, .otherRelative, .charity], kinds := [.gift], tax := "Droits de mutation à titre gratuit (donations, successions)", unpriced := some "the rate for this recipient (grandchild, sibling, nieceNephew, otherRelative, charity) is not in the research", statute := "" }]

def classOf (cs : List Cls) (t : Transfer) : Option Cls :=
  cs.find? fun c => c.rels.contains t.relation && c.kinds.contains t.kind && decide (c.minAge ≤ t.recipientAge) && decide (t.recipientAge ≤ c.maxAge)

def base (c : Cls) (t : Transfer) (x : TransferX) : Option Int := if c.real then realPropertyPart t x else some (pos t.statutoryValue)

def chargeOf (c : Cls) (t : Transfer) (x : TransferX) (i : Nat) : Option Charge :=
  match c.unpriced, c.rate, base c t x with
  | none, some r, some b =>
    some (charge .estate c.tax b (fun v => pos (v - c.exempt)) (fun v => r.due v)
      (event := (if t.kind == .gift then "gift " else "inheritance ") ++ toString (i + 1)) (statute := c.statute))
  | _, _, _ => none

/-- Do not silently price an unrecognized transfer class as another class. -/
def inputIssue (g : CanonGlobal) (i : Nat) : Option String :=
  let j := (arrField g.raw "transfers").toList.getD i Lean.Json.null
  let k := strField j "kind"
  let r := strField j "relation"
  if !(["gift", "inheritance"]).contains k then some "transfer kind missing or unrecognized"
  else if !(["spouse", "child", "grandchild", "parent", "sibling", "nieceNephew", "otherRelative", "unrelated", "charity"]).contains r then some "recipient relationship missing or unrecognized"
  else none

def charges (cs : List Cls) (g : CanonGlobal) : List Charge :=
  (transfersX g).zipIdx.filterMap fun ((t, x), i) =>
    if (inputIssue g i).isSome then none else (classOf cs t).bind fun c => chargeOf c t x i

def noteOf (c : Cls) (t : Transfer) (x : TransferX) (i : Nat) : Option String :=
  match c.unpriced with
  | some why => some ("4300 " ++ c.tax ++ ": transfer " ++ toString (i + 1) ++ ": not computed: " ++ why)
  | none => if c.rate.isSome && (base c t x).isNone then
      some ("4300 " ++ c.tax ++ ": transfer " ++ toString (i + 1) ++ ": not computed: input absent (\"transfers\"[" ++ toString i ++ "].\"assetKind\")")
    else none

def notesOf (cs : List Cls) (g : CanonGlobal) : List String :=
  ((transfersX g).zipIdx.filterMap fun ((t, x), i) =>
    match inputIssue g i with
    | some why => some ("4300 Droits de mutation à titre gratuit (donations, successions): transfer " ++ toString (i + 1) ++ ": not computed: " ++ why)
    | none => (classOf cs t).bind fun c => noteOf c t x i).eraseDups ++
  (if g.entity == .company && g.transfers.isEmpty && !(arrField g.raw "transfers").isEmpty
   then ["4300 Droits de mutation à titre gratuit: company transfer input not parsed; not computed"] else [])

def family25 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"child\"}]}") == [0]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"child\"}]}") == [0]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"unrelated\"}]}") == [200000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"unrelated\"}]}") == [300000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"grandchild\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"child\"}]}") == [0]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"child\"}]}") == [0]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"unrelated\"}]}") == [200000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"unrelated\"}]}") == [300000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"grandchild\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end GnGlobal.F2Gifts11
