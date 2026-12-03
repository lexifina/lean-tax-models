import TaxKernel.Global2

/-!
# DO 14: Impuesto sobre sucesiones y donaciones (4300), generated (2026-11-23)

Kind `by_relation_table`, input `transfers`. PwC WWTS Dominican Republic (reviewed 25.8.2026).
2025: inheritance tax 3 % charged to the successors and beneficiaries, gifts to individuals 27 % (withholding), Ley 2569 (PwC Dominican Republic 25.8.2026; Ley 30-26 of June 2026 changes neither; B)
2026: Ley 30-26 arts. 55-56 (in force 18 June 2026): new exemptions of Ley 2569-50 arts. 8 and 21, see below; rates 3 % and 27 % kept
Parameters:
* inheritance tax / gift tax (inheritance): 3 (2025) -> 3 (2026); Ley 2569 de 1950 (sucesiones y donaciones)
* inheritance tax / gift tax (gift): 27 (2025) -> 27 (2026); Ley 2569 de 1950 (sucesiones y donaciones)
* charity: None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace DoGlobal.F2Gifts14
open TaxKernel TaxKernel.Global

def name : String := "4300 Impuesto sobre sucesiones y donaciones (F2)"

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
  [{ rels := [.spouse, .child, .grandchild, .parent, .sibling, .nieceNephew, .otherRelative, .unrelated], kinds := [.inheritance], tax := "Impuesto sobre sucesiones y donaciones", rate := some { bands := [{ rateNum := 3 }], rateDen := 100 }, statute := "Ley 2569 de 1950 (sucesiones y donaciones) (sucesiones 3 %)" },
   { rels := [.spouse, .child, .grandchild, .parent, .sibling, .nieceNephew, .otherRelative, .unrelated], kinds := [.gift], tax := "Impuesto sobre sucesiones y donaciones", rate := some { bands := [{ rateNum := 27 }], rateDen := 100 }, statute := "Ley 2569 de 1950 (sucesiones y donaciones) (donaciones a personas físicas 27 %)" },
   { rels := [.charity], kinds := [.inheritance, .gift], tax := "Impuesto sobre sucesiones y donaciones", unpriced := some "the exemption of non-profit recipients was not read", statute := "Ley 2569 de 1950 (sucesiones y donaciones)" }]

def classes26 : List Cls :=
  [{ rels := [.spouse, .child, .grandchild, .parent, .sibling, .nieceNephew, .otherRelative, .unrelated], kinds := [.inheritance], tax := "Impuesto sobre sucesiones y donaciones", rate := some { bands := [{ rateNum := 3 }], rateDen := 100 }, statute := "Ley 2569 de 1950 (sucesiones y donaciones) (sucesiones 3 %)" },
   { rels := [.spouse, .child, .grandchild, .parent, .sibling, .nieceNephew, .otherRelative, .unrelated], kinds := [.gift], tax := "Impuesto sobre sucesiones y donaciones", rate := some { bands := [{ rateNum := 27 }], rateDen := 100 }, statute := "Ley 2569 de 1950 (sucesiones y donaciones) (donaciones a personas físicas 27 %)" },
   { rels := [.charity], kinds := [.inheritance, .gift], tax := "Impuesto sobre sucesiones y donaciones", unpriced := some "the exemption of non-profit recipients was not read", statute := "Ley 2569 de 1950 (sucesiones y donaciones)" }]

def classOf (cs : List Cls) (t : Transfer) : Option Cls :=
  cs.find? fun c => c.rels.contains t.relation && c.kinds.contains t.kind && decide (c.minAge ≤ t.recipientAge) && decide (t.recipientAge ≤ c.maxAge)

/-- Ley No. 2569 art. 15 as replaced by the Ley No. 253-12 art. 41 (Dirección General de Impuestos Internos,
dgii.gov.do, read 3 Dec 2026): «Toda transmisión de bienes hecha por acto de donación entre vivos, queda sujeta al
pago de un impuesto equivalente a la tasa del impuesto sobre la renta de personas jurídicas ... La base del
impuesto será el valor donado». The value donated is the value of the gift: a lower assessed figure on the record
does not reduce it. -/
def valorDonado (t : Transfer) : Int := if t.kind == .gift then max t.value t.statutoryValue else t.statutoryValue

def base (c : Cls) (t : Transfer) (x : TransferX) : Option Int := if c.real then realPropertyPart t x else some (pos (valorDonado t))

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

/-! Ley 30-26 (promulgated 18 June 2026, in force from promulgation and publication, art. 62), read 2 Dec 2026 in the
Presidency's copy. Art. 55 rewrites Ley 2569-50 art. 8: exempt are «Las transmisiones cuyo valor total sea inferior a
un millón de pesos (RD$1,000,000.00) y, cuando se trate de parientes en línea directa del De-Cujus, aquellas cuyo valor
total sea inferior a dos millones de pesos (RD$2,000,000.00)». Art. 56 rewrites art. 21: exempt are the gifts «que no
alcancen el valor establecido en el mínimo exento del Impuesto sobre la Renta del artículo 296 del Código Tributario»
(RD$416,220 for 2026), successive gifts being added up over the year. A transfer dated before 18 June 2026 keeps the
earlier rule; an undated one of the year is read under the new one. Art. 57 (the gift rate equal to the succession
rate «para los supuestos previstos en la parte capital» of art. 17) is not applied: art. 17 was not read. -/
def rawTransfers (g : CanonGlobal) : List Lean.Json :=
  match g.raw.getObjVal? "transfers" with | .ok (.arr xs) => xs.toList | _ => []
def underLey30 (g : CanonGlobal) (i : Nat) : Bool :=
  match (rawTransfers g)[i]? with
  | some j => (match j.getObjValAs? String "date" with | .ok d => !(d < "2026-06-18") | .error _ => true)
  | none => true
def directLine (r : Relation) : Bool := r == .child || r == .grandchild || r == .parent
def giftSum (g : CanonGlobal) : Int := isum ((g.transfers.filter fun t => t.kind == .gift).map fun t => pos (valorDonado t))
def exempt26 (g : CanonGlobal) (t : Transfer) (i : Nat) : Bool :=
  underLey30 g i &&
    (if t.kind == .inheritance then decide (t.statutoryValue < 1000000) || (directLine t.relation && decide (t.statutoryValue < 2000000))
     else if t.kind == .gift then decide (giftSum g < 416220) else false)
def charges26 (g : CanonGlobal) : List Charge :=
  (transfersX g).zipIdx.filterMap fun ((t, x), i) =>
    if exempt26 g t i then none else (classOf classes26 t).bind fun c => chargeOf c t x i

def family25 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [30000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [270000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [30000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [270000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end DoGlobal.F2Gifts14
