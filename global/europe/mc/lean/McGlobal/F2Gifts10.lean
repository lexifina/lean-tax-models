import McGlobal.Pit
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
* inheritance and gift duty by relation (share received): 10 (2025) -> 10 (2026); Successions : loi 276 art. 1 (loi 1.481 art. 56) ; libéralités : loi 580 art. 16. Entre oncles ou tantes, neveux ou nièces : 10 %.
* inheritance and gift duty by relation (share received): 13 (2025) -> 13 (2026); Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public
* inheritance and gift duty by relation (share received): 16 (2025) -> 16 (2026); Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public
* unpriced: inheritance charity: None (2025) -> None (2026); 
* unpriced: gift grandchild, charity: None (2025) -> None (2026); 
* Part successorale du petit-enfant en ligne directe: 0 (2025) -> 0 (2026); Loi 704 du 5 juin 1961, art. 2 : « les deuxième et troisième alinéas de l’article premier de la Loi n° 276, du 2 octobre 1939, sont et demeurent abrogés » ; alinéa « en ligne directe » ; loi 1.481, art. 56. Part successorale du petit-enfant : aucun droit proportionnel (2025 et 2026).

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
Les contrôles générés ne constituent pas une référence indépendante.

Loi 276 art. 1 (loi 1.481 art. 56): « pour la part nette recueillie par chaque ayant droit » ;
« entre oncles ou tantes, neveux ou nièces 10 % » et « entre personnes non parentes 16 % ».
Loi 580 art. 16: « À dix francs par cent francs […] entre oncles ou tantes, neveux ou nièces ».
Le tarif des personnes non parentes suppose que cette qualité est établie. Convention successorale franco-
monégasque, arts. 1 et 2: les biens immobiliers dans la succession d'un ressortissant de l'un des deux États
ne sont imposables que dans l'État de situation ; les donations entre vifs ne sont pas visées par la convention.
Successions 2025/2026 : loi 276, art. 1 « pour la part nette recueillie par chaque ayant droit » ; loi 1.211, art. 4 « La fraction de franc ou d’euro égale à 0,50 est comptée pour un » ; « applicable également au résultat de la liquidation ». Une liquidation par succession et par ayant droit.
Voir et : textes officiels, années 2025/2026, empreintes et conditions.

Loi 704 du 5 juin 1961, art. 2 : « les deuxième et troisième alinéas de l’article premier de la Loi n° 276, du 2 octobre 1939, sont et demeurent abrogés » ; alinéa « en ligne directe » ; loi 1.481, art. 56. Part successorale du petit-enfant : aucun droit proportionnel (2025 et 2026). Voir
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
   { rels := [.nieceNephew], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Successions : loi 276 art. 1 (loi 1.481 art. 56) ; libéralités : loi 580 art. 16. Entre oncles ou tantes, neveux ou nièces : 10 %." },
   { rels := [.otherRelative], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{ rateNum := 13 }], rateDen := 100 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.unrelated], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{ rateNum := 4 }], rateDen := 25 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.charity], kinds := [.inheritance], tax := "Inheritance and gift tax", unpriced := some "the rate for this recipient (charity) is not in the research", statute := "" },
   { rels := [.grandchild, .charity], kinds := [.gift], tax := "Inheritance and gift tax", unpriced := some "the rate for this recipient (grandchild, charity) is not in the research", statute := "" },
   { rels := [.grandchild], kinds := [.inheritance], tax := "Inheritance and gift tax", rate := some { bands := [{}], rateDen := 1 }, statute := "Loi 704 du 5 juin 1961, art. 2 : « les deuxième et troisième alinéas de l’article premier de la Loi n° 276, du 2 octobre 1939, sont et demeurent abrogés » ; alinéa « en ligne directe » ; loi 1.481, art. 56. Part successorale du petit-enfant : aucun droit proportionnel (2025 et 2026)." }]

def classes26 : List Cls :=
  [{ rels := [.child], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{}], rateDen := 1 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.parent], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{}], rateDen := 1 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.spouse], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{}], rateDen := 1 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.sibling], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{ rateNum := 2 }], rateDen := 25 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.nieceNephew], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Successions : loi 276 art. 1 (loi 1.481 art. 56) ; libéralités : loi 580 art. 16. Entre oncles ou tantes, neveux ou nièces : 10 %." },
   { rels := [.otherRelative], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{ rateNum := 13 }], rateDen := 100 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.unrelated], kinds := [.inheritance, .gift], tax := "Inheritance and gift tax", rate := some { bands := [{ rateNum := 4 }], rateDen := 25 }, statute := "Ordonnance du 29.4.1828 and Loi n. 1.381 (droits de mutation par deces); Mon Service Public" },
   { rels := [.charity], kinds := [.inheritance], tax := "Inheritance and gift tax", unpriced := some "the rate for this recipient (charity) is not in the research", statute := "" },
   { rels := [.grandchild, .charity], kinds := [.gift], tax := "Inheritance and gift tax", unpriced := some "the rate for this recipient (grandchild, charity) is not in the research", statute := "" },
   { rels := [.grandchild], kinds := [.inheritance], tax := "Inheritance and gift tax", rate := some { bands := [{}], rateDen := 1 }, statute := "Loi 704 du 5 juin 1961, art. 2 : « les deuxième et troisième alinéas de l’article premier de la Loi n° 276, du 2 octobre 1939, sont et demeurent abrogés » ; alinéa « en ligne directe » ; loi 1.481, art. 56. Part successorale du petit-enfant : aucun droit proportionnel (2025 et 2026)." }]

def classOf (cs : List Cls) (t : Transfer) : Option Cls :=
  cs.find? fun c => c.rels.contains t.relation && c.kinds.contains t.kind && decide (c.minAge ≤ t.recipientAge) && decide (t.recipientAge ≤ c.maxAge)

def base (c : Cls) (t : Transfer) (x : TransferX) : Option Int := if c.real then realPropertyPart t x else some (pos t.statutoryValue)

def chargeOf (c : Cls) (t : Transfer) (x : TransferX) (i : Nat) : Option Charge :=
  match c.unpriced, c.rate, base c t x with
  | none, some r, some b =>
    some (charge .estate c.tax b (fun v => pos (v - c.exempt)) (fun v => r.due v)
      (event := (if t.kind == .gift then "gift " else "inheritance ") ++ toString (i + 1)) (statute := c.statute))
  | _, _, _ => none

def noteOf (c : Cls) (t : Transfer) (x : TransferX) (i : Nat) : Option String :=
  match c.unpriced with
  | some why => some ("4300 " ++ c.tax ++ ": transfer " ++ toString (i + 1) ++ ": not computed: " ++ why)
  | none => if c.rate.isSome && (base c t x).isNone then
      some ("4300 " ++ c.tax ++ ": transfer " ++ toString (i + 1) ++ ": not computed: input absent (\"transfers\"[" ++ toString i ++ "].\"assetKind\")")
    else none


open Lean

def classifiedTransfer (year : Nat) (raw : Json) (transfer : Transfer) : Except String Transfer := do
  unless [.text "inheritance", PropRead.text "gift"].contains (readKey raw "kind" readStrVal) do
    throw "kind of gratuitous transfer not established"
  if let some date := propVal raw "date" then
    let .ok text := date.getStr? | throw "transfer date not established"
    let some (eventYear, _) := parseIsoDate text | throw "transfer date not established"
    if eventYear != year then throw "transfer outside the selected tax year"
  let situs := readKey raw "situs" readStrVal
  if let some place := propVal raw "assetCountry" then
    if place != Json.str "MC" then throw "foreign or unclassified asset location: domestic tariff not applied"
  unless [PropRead.absent, .text "MC"].contains situs do
    let isLand := [PropRead.text "land", .text "realEstate", .text "home"].contains (readKey raw "assetKind" readStrVal)
    let nationality := readKey raw "decedentNationality" readStrVal
    if transfer.kind == .inheritance && situs == .text "FR" && isLand &&
        [PropRead.text "FR", .text "MC"].contains nationality then
      throw "French immovable in an FR/MC national's succession: no MC duty under convention art. 2"
    throw "foreign or unclassified situs: domestic tariff not applied"
  unless [PropRead.absent, .flag false].contains (readKey raw "trust" readBoolVal) do
    throw "trust qualification, net valuation and proof of relationship not assessed"
  for key in ["trustee", "settlor", "trustType"] do
    if (propVal raw key).isSome then throw "trust qualification, net valuation and proof of relationship not assessed"
  unless [PropRead.absent, .text "fullOwnership"].contains (readKey raw "right" readStrVal) do
    throw "valuation of a partial property right not assessed"
  let relation := readKey raw "relation" readStrVal
  match readKey raw "civilContract" readStrVal with
  | .absent | .text "none" =>
    if (propVal raw "contractRegisteredOn").isSome then throw "registered contract type not established"
  | .text "contratDeCohabitation" =>
    unless [PropRead.text "child", .text "parent", .text "grandchild", .text "sibling", .text "nieceNephew",
            .text "uncleAunt", .text "uncle", .text "aunt", .text "otherRelative"].contains relation do
      throw "family relationship under the cohabitation contract not established"
  | _ => throw "civil partnership tariff, effectiveness and any subsequent gift adjustment not assessed"
  match relation with
  | .text "uncleAunt" | .text "uncle" | .text "aunt" => return { transfer with relation := .nieceNephew }
  | .text key =>
    unless ["spouse", "child", "grandchild", "parent", "sibling", "nieceNephew", "otherRelative", "unrelated", "charity"].contains key do
      throw "recipient relationship not classified; non-relationship not established"
    return transfer
  | _ => throw "recipient relationship missing or unreadable; non-relationship not established"

structure NetShare where
  recipient : Nat
  estate : Option String
  relation : Relation
  line : Charge
  cents : Int
  conflict : Bool := false

inductive SettlementRow where
  | ordinary (result : Option Charge × Option String)
  | share (part : NetShare)

def netShare (record : Json) (transfer : Transfer) (cls : Cls) (line : Charge) : Except String NetShare := do
  let recipient ← match record.getObjVal? "person" with
    | .error _ => pure transfer.person
    | .ok val => val.getNat?.mapError fun _ => "recipient index not established"
  let estate ← match propVal record "estateId" with
    | none => pure none
    | some (.str key) => if key.trimAscii.isEmpty then throw "empty estate identifier" else pure (some key)
    | _ => throw "estate identifier not established"
  let assessed ← match propVal record "assessed" with
    | none => pure (-1 : Int)
    | some val => val.getInt?.mapError fun _ => "assessed net share not established"
  if assessed < -1 then throw "assessed net share not established"
  if assessed == -1 then
    let some val := propVal record "value" | throw "net share value not established"
    let .ok _ := val.getNat? | throw "net share value not established"
  let some rate := cls.rate | throw "inheritance rate not established"
  let [band] := rate.bands | throw "ordinary flat inheritance tariff not established"
  unless band.upTo < 0 && band.fixed == 0 && band.rateNum >= 0 && rate.rateDen > 0 &&
      100 % rate.rateDen == 0 && !rate.whole && rate.minimum == 0 && cls.exempt == 0 do
    throw "ordinary flat inheritance tariff not established"
  return { recipient, estate, relation := transfer.relation, line,
           cents := line.relieved * band.rateNum * (100 / rate.rateDen) }

def addSettlementRow (row : SettlementRow) (rows : List SettlementRow) : List SettlementRow := Id.run do
  let .share part := row | return row :: rows
  let some key := part.estate | return row :: rows
  let same := fun (item : SettlementRow) => match item with
    | .share other => other.recipient == part.recipient && other.estate == some key
    | _ => false
  let some (.share other) := rows.find? same | return row :: rows
  let line := { part.line with base := part.line.base + other.line.base,
                               relieved := part.line.relieved + other.line.relieved }
  return .share { part with line, cents := part.cents + other.cents,
                            conflict := other.conflict || part.relation != other.relation } :: rows.filter (!same ·)

def NetShare.residual (part : NetShare) : Int := part.cents - 100 * divR .halfUp part.cents 100

def estateAmbiguous (part : NetShare) (parts : List NetShare) : Bool := Id.run do
  if part.residual == 0 then return false
  let peers := parts.filter fun other => !other.conflict && other.recipient == part.recipient && other.relation == part.relation
  let unknown := (peers.filter (·.estate.isNone)).map NetShare.residual
  if unknown.isEmpty then return false
  let named := (peers.filter (·.estate.isSome)).map NetShare.residual
  let bounds := if part.estate.isSome then [part.residual] else named
  let lower := (unknown.map (min 0)).sum + bounds.foldl min 0
  let upper := (unknown.map (max 0)).sum + bounds.foldl max 0
  return lower < -50 || upper >= 50

def settlementEntry (cs : List Cls) (year : Nat) (transfer : Transfer) (extra : TransferX)
    (record : Json) (index : Nat) : Except String SettlementRow := do
  let actual ← classifiedTransfer year record transfer
  let some cls := classOf cs actual | throw "class not priced"
  let line := chargeOf cls actual extra index
  let ordinary := SettlementRow.ordinary (line, noteOf cls actual extra index)
  if actual.kind != .inheritance then return ordinary
  let some chargeLine := line | return ordinary
  return .share (← netShare record actual cls chargeLine)

def classifiedRows (cs : List Cls) (person : CanonGlobal) : List (Option Charge × Option String) := Id.run do
  let raw := (arrField person.raw "transfers").toList
  let entries := ((transfersX person).zip raw).zipIdx.map fun (((transfer, extra), record), index) =>
    match settlementEntry cs person.year transfer extra record index with
    | .ok result => result
    | .error reason => .ordinary (none, some s!"4300 transfer {index + 1}: {reason}")
  let rows := entries.foldr addSettlementRow []
  let parts := rows.filterMap fun | .share part => some part | _ => none
  return rows.map fun
    | .ordinary result => result
    | .share part =>
      if part.conflict then (none, some s!"4300 {part.line.event}: conflicting recipient relationships for one estate")
      else if estateAmbiguous part parts then (none, some s!"4300 {part.line.event}: estate identity needed to settle fractional net shares")
      else let duty := divR .halfUp part.cents 100
           (some { part.line with gross := duty, due := duty }, none)

def charges (cs : List Cls) (person : CanonGlobal) : List Charge :=
  (classifiedRows cs person).filterMap (·.1)

def notesOf (cs : List Cls) (person : CanonGlobal) : List String :=
  ((classifiedRows cs person).filterMap (·.2)).eraseDups

def family25 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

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
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == [0]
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
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == [0]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end McGlobal.F2Gifts10
