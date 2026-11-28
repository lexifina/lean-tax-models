import TaxKernel.Global2

/-!
# SI 17: Davek na dediščine in darila (4300), generated (2026-11-23)

Kind `by_relation_table`, input `transfers`. FURS guidance, 6th edition (November 2024), still served 23.11.2026.
2025: Davek na dediscine in darila (ZDDD), FURS official guidance (6th edition, November 2024), the edition the FURS area page (refreshed 16.12.2025) still serves on 23.11.2026, so it states the law for 2025 and 2026: the recipient pays on the value received net of debts, costs and charges; first-order heirs and donees (spouse, children; also children-in-law and stepchildren) are exempt (ZDDD art. 9); for movables the base is reduced by EUR 5,000 and gifts of movables below EUR 5,000 are not taxed; marginal rates by band (art. 8): second order (parents, brothers and sisters and their descendants) 5 % to EUR 10,000, 6 % to 50,000, 7 % to 100,000, 8 % to 200,000, 10 % to 300,000, 12 % to 400,000, 14 % above; third order (grandparents) 8, 9, 10, 11, 13, 15, 17 %; all others 12, 16, 20, 25, 30, 35, 39 % (the table gives the cumulative amounts, e.g. EUR 500 + 6 % above 10,000). FURS example: EUR 28,333.33 inherited by a second-order heir: 500 + 6 % of 18,333.33 = EUR 1,600.
2026: Davek na dediscine in darila (ZDDD), FURS official guidance (6th edition, November 2024), the edition the FURS area page (refreshed 16.12.2025) still serves on 23.11.2026, so it states the law for 2025 and 2026: the recipient pays on the value received net of debts, costs and charges; first-order heirs and donees (spouse, children; also children-in-law and stepchildren) are exempt (ZDDD art. 9); for movables the base is reduced by EUR 5,000 and gifts of movables below EUR 5,000 are not taxed; marginal rates by band (art. 8): second order (parents, brothers and sisters and their descendants) 5 % to EUR 10,000, 6 % to 50,000, 7 % to 100,000, 8 % to 200,000, 10 % to 300,000, 12 % to 400,000, 14 % above; third order (grandparents) 8, 9, 10, 11, 13, 15, 17 %; all others 12, 16, 20, 25, 30, 35, 39 % (the table gives the cumulative amounts, e.g. EUR 500 + 6 % above 10,000). FURS example: EUR 28,333.33 inherited by a second-order heir: 500 + 6 % of 18,333.33 = EUR 1,600.
Parameters:
* Davek na dediščine in darila: None (2025) -> None (2026); 
* Davek na dediščine in darila: [[10000, '5'], [50000, '6'], [100000, '7'], [200000, '8'], [300000, '10'], [400000, '12'], [-1, '14']] (2025) -> [[10000, '5'], [50000, '6'], [100000, '7'], [200000, '8'], [300000, '10'], [400000, '12'], [-1, '14']] (2026); 
* Davek na dediščine in darila: [[10000, '12'], [50000, '16'], [100000, '20'], [200000, '25'], [300000, '30'], [400000, '35'], [-1, '39']] (2025) -> [[10000, '12'], [50000, '16'], [100000, '20'], [200000, '25'], [300000, '30'], [400000, '35'], [-1, '39']] (2026); 
* Davek na dediščine in darila: None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were generated from the same formulas; they are compilation examples, not independent statutory checks.
-/

/- ZDDD § 9 exempts all descendants, including grandchildren. FURS official explanation:
https://www.fu.gov.si/fileadmin/Internet/Davki_in_druge_dajatve/Podrocja/Davek_na_dediscine_in_darila/Opis/Dedni_redi_in_davcne_oprostitve.docx (read 2026-11-26). -/
namespace SiGlobal.F2Gifts17
open TaxKernel TaxKernel.Global

def name : String := "4300 Davek na dediščine in darila (F2)"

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
  [{ rels := [.spouse, .child, .grandchild], kinds := [.inheritance, .gift], tax := "Davek na dediščine in darila", statute := "Zakon o davku na dediščine in darila (ZDDD) čl. 8, 9, 13: first order exempt" },
   { rels := [.parent, .sibling, .nieceNephew], kinds := [.inheritance, .gift], tax := "Davek na dediščine in darila", rate := some { bands := [{ upTo := 10000, rateNum := 5 }, { upTo := 50000, rateNum := 6 }, { upTo := 100000, rateNum := 7 }, { upTo := 200000, rateNum := 8 }, { upTo := 300000, rateNum := 10 }, { upTo := 400000, rateNum := 12 }, { rateNum := 14 }], rateDen := 100 }, statute := "Zakon o davku na dediščine in darila (ZDDD) čl. 8, 9, 13: second order (parents, siblings and their descendants), 5-14 % marginal" },
   { rels := [.unrelated], kinds := [.inheritance, .gift], tax := "Davek na dediščine in darila", rate := some { bands := [{ upTo := 10000, rateNum := 12 }, { upTo := 50000, rateNum := 16 }, { upTo := 100000, rateNum := 20 }, { upTo := 200000, rateNum := 25 }, { upTo := 300000, rateNum := 30 }, { upTo := 400000, rateNum := 35 }, { rateNum := 39 }], rateDen := 100 }, statute := "Zakon o davku na dediščine in darila (ZDDD) čl. 8, 9, 13: other recipients, marginal bands" },
   { rels := [.otherRelative, .charity], kinds := [.inheritance, .gift], tax := "Davek na dediščine in darila", unpriced := some "the succession order of this recipient (other relative, non-profit) is not settled by the research", statute := "Zakon o davku na dediščine in darila (ZDDD) čl. 8, 9, 13" }]

def classes26 : List Cls :=
  [{ rels := [.spouse, .child, .grandchild], kinds := [.inheritance, .gift], tax := "Davek na dediščine in darila", statute := "Zakon o davku na dediščine in darila (ZDDD) čl. 8, 9, 13: first order exempt" },
   { rels := [.parent, .sibling, .nieceNephew], kinds := [.inheritance, .gift], tax := "Davek na dediščine in darila", rate := some { bands := [{ upTo := 10000, rateNum := 5 }, { upTo := 50000, rateNum := 6 }, { upTo := 100000, rateNum := 7 }, { upTo := 200000, rateNum := 8 }, { upTo := 300000, rateNum := 10 }, { upTo := 400000, rateNum := 12 }, { rateNum := 14 }], rateDen := 100 }, statute := "Zakon o davku na dediščine in darila (ZDDD) čl. 8, 9, 13: second order (parents, siblings and their descendants), 5-14 % marginal" },
   { rels := [.unrelated], kinds := [.inheritance, .gift], tax := "Davek na dediščine in darila", rate := some { bands := [{ upTo := 10000, rateNum := 12 }, { upTo := 50000, rateNum := 16 }, { upTo := 100000, rateNum := 20 }, { upTo := 200000, rateNum := 25 }, { upTo := 300000, rateNum := 30 }, { upTo := 400000, rateNum := 35 }, { rateNum := 39 }], rateDen := 100 }, statute := "Zakon o davku na dediščine in darila (ZDDD) čl. 8, 9, 13: other recipients, marginal bands" },
   { rels := [.otherRelative, .charity], kinds := [.inheritance, .gift], tax := "Davek na dediščine in darila", unpriced := some "the succession order of this recipient (other relative, non-profit) is not settled by the research", statute := "Zakon o davku na dediščine in darila (ZDDD) čl. 8, 9, 13" }]

def classOf (cs : List Cls) (t : Transfer) : Option Cls :=
  cs.find? fun c => c.rels.contains t.relation && c.kinds.contains t.kind && decide (c.minAge ≤ t.recipientAge) && decide (t.recipientAge ≤ c.maxAge)

/- Slovenia national, 2025/2026.
ZDDD čl. 2: "Med premičnine se štejejo tudi vrednostni papirji in denar."
Čl. 5: "Pri premičninah se davčna osnova, zniža za 5.000 evrov."
Official FURS6th edition, November2024, fetched2026-11-28:
https://www.fu.gov.si/fileadmin/Internet/Davki_in_druge_dajatve/Podrocja/Davek_na_dediscine_in_darila/Opis/Obdavcitev_z_davkom_na_dediscine_in_darila.docx
Hash/version/conditions
Explicit cash is a whole-property fact. This cash profile has one transfer,
no prior donor gifts, and no mixed-property amounts; aggregation is uncomputed.
-/
def explicitCashAt (g : CanonGlobal) (i : Nat) : Bool :=
  strField (((arrField g.raw "transfers").toList).getD i Lean.Json.null) "assetKind" == "cash"

def cashDetailsUnresolved (g : CanonGlobal) (t : Transfer) (x : TransferX) (i : Nat) : Bool :=
  explicitCashAt g i && (g.transfers.length != 1 || !t.prior.isEmpty ||
    decide (x.realPropertyValue > 0) || decide (t.homeValue > 0) || decide (t.businessValue > 0))

def base (c : Cls) (t : Transfer) (x : TransferX) (cash : Bool := false) : Option Int :=
  if c.real then realPropertyPart t x
  else some (pos (t.statutoryValue - if x.assetKind == some .listedShares || cash then 5000 else 0))

def chargeOf (c : Cls) (t : Transfer) (x : TransferX) (i : Nat) (cash : Bool := false) : Option Charge :=
  match c.unpriced, c.rate, base c t x cash with
  | none, some r, some b =>
    some (charge .estate c.tax b (fun v => pos (v - c.exempt)) (fun v => r.due v)
      (event := (if t.kind == .gift then "gift " else "inheritance ") ++ toString (i + 1))
      (statute := c.statute ++ (if x.assetKind == some .listedShares || cash then
        "; ZDDD čl. 2, 5: movable-property deduction EUR 5,000" else "")))
  | _, _, _ => none

def charges (cs : List Cls) (g : CanonGlobal) : List Charge :=
  (transfersX g).zipIdx.filterMap fun ((t, x), i) => (classOf cs t).bind fun c =>
    if c.rate.isSome && cashDetailsUnresolved g t x i then none
    else chargeOf c t x i (explicitCashAt g i)

def noteOf (c : Cls) (t : Transfer) (x : TransferX) (i : Nat) (cash : Bool := false) : Option String :=
  match c.unpriced with
  | some why => some ("4300 " ++ c.tax ++ ": transfer " ++ toString (i + 1) ++ ": not computed: " ++ why)
  | none => if c.rate.isSome && (base c t x cash).isNone then
      some ("4300 " ++ c.tax ++ ": transfer " ++ toString (i + 1) ++ ": not computed: property type not supplied")
    else none

def notesOf (cs : List Cls) (g : CanonGlobal) : List String :=
  ((transfersX g).zipIdx.filterMap fun ((t, x), i) => (classOf cs t).bind fun c =>
    if c.rate.isSome && cashDetailsUnresolved g t x i then
      some ("4300 " ++ c.tax ++ ": cash transfer not computed: donor aggregation or mixed-property facts are incomplete")
    else noteOf c t x i (explicitCashAt g i)).eraseDups
  ++ (if (transfersX g).zipIdx.any (fun ((t, x), i) =>
      (t.relation == .parent || t.relation == .sibling || t.relation == .nieceNephew || t.relation == .unrelated) &&
      x.assetKind != some .listedShares && !(explicitCashAt g i)) then
    ["4300 Davek na dediščine in darila: movable-property deduction applied to explicit listed securities and complete cash transfers; other property splits are unresolved"] else [])

def family25 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"parent\"}]}") == [120400]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"parent\"}]}") == [120400]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"unrelated\"}]}") == [341600]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"unrelated\"}]}") == [341600]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"grandchild\"}]}")).length == 0
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}")).length == 0
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"parent\"}]}") == [120400]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"parent\"}]}") == [120400]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"unrelated\"}]}") == [341600]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"unrelated\"}]}") == [341600]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"grandchild\"}]}")).length == 0
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"grandchild\"}]}")).length == 0
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

#guard dues family25 (gl "{\"id\":\"movable\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"movable\",\"adults\":[{\"age\":40,\"wages\":0}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":10000,\"relation\":\"parent\",\"assetKind\":\"listedShares\"}]}") == [250]
end SiGlobal.F2Gifts17
