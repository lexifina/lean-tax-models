import TaxKernel.Global
import TaxKernel.Global2.Basket
import TaxKernel.Global2.Assets
import TaxKernel.Global2.Vehicle
import TaxKernel.Global2.Property
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# TaxKernel.Global2.Records (2.16.0, 2026-11-23): stamped documents, securities trades, gambling, purchases, net wealth

Optional inputs, **absent by default** (the 2.14.0 / 2.15.0 pattern). A `--global` line may carry:

* top-level lists of records, each record an object (amounts in whole units of the model's currency):
  * `"documents"`: stamped instruments: `kind` (`receipt`, `contract`, `lease`, `loan` (loan or credit), `shareTransfer`,
    `cheque`, `bill` (bill of exchange, promissory note), `insurancePolicy`, `powerOfAttorney`, `other`), `amount` (the
    stated amount; for an insurance policy the premium), `date`, `paymentMethod` (`cash`, `cheque`, `transfer`, `card`,
    `mobileMoney`, `other`), `role` (`issuer`, the default: the entity draws up, signs or issues it; `holder`: it is
    issued to the entity), `counterparty` (`individual`, `company`, `state`, `bank`, `nonResident`, `other`), `count`
    (identical instruments, default 1), `sheets` (default 1), `termMonths` (a loan's term in started months),
    `onDemand` (a loan payable on demand), `class` (a sub-kind as the model names it);
  * `"securitiesTrades"`: `value` (the consideration), `date`, `domestic` (the issuer is domestic), `dealer` (a
    securities dealer is party or intermediary), `listed`, `side` (`buy`, the default, or `sell`), `kind` (`share`,
    `bond`, `fund`, `other`), `class`;
  * `"gambling"`: one record per kind (or per prize, where a tax has a threshold per prize): `kind` (`lottery`,
    `betting`, `casino`, `gamingMachine`, `bingo`, `raffle`, `promotion`, `online`, `other`), `stakes`, `winnings`,
    `date`, `role` (`player`, the default, or `operator`: stakes received and prizes paid by the entity), `class`;
  * `"purchases"` (the 2.0 canon's list, read by the 2.0 transfer duties as before): 2.16.0 reads two more optional
    fields of a purchase record, `date` and `used` (a used vehicle or second-hand good), beside `kind` (the 2.0 asset
    kinds), `price` and `assessed`;
* `"netWealth"`: an object with `assets` and `liabilities` (whole units, >= 0) or the `net` figure (any sign);
* two extensions of earlier records: `"property"."buildingKind"` and `"property"."locality"` (free strings, as the
  model's value table names them; `AreaValueLevy`) and `"km"` on a vehicle record (kilometres driven in the year;
  `KmLevy`).

A list or key that is missing or `null` is **absent**; a value of the wrong kind (a number < 0, a `kind` outside the
list, a date not `YYYY-MM-DD`, a list that is not an array) is **unreadable**. Nothing in the kernel before 2.16.0, and
no model, reads these keys except `"purchases"` (whose 2.0 reading is unchanged): every existing model's output on every
existing input is unchanged (two-kernel check `global/kcheck216/compat216.json`).

`RecordLevy`: a tax on each record of one list, selected by `kinds` and conditions (`RecCond`: a text, a flag or a
number of the record), on a base (`RecBase`: a field, the highest of several, or none for a fixed stamp), `ratio`,
`exempt`, a threshold `above` (a record whose base is at most it is not taxed), a `PropRate` table, a `fixed` amount per
instrument (or per sheet), a rate per month of the term (`perMonth`, at most that many months), a `cap` per instrument,
times `count`; dated `validFrom <= date < validTo` as `TransferLevy` (a record dated in another year than the model's is
listed, not computed). `WealthLevy`: a table on the net wealth (or the assets), or a surcharge whose rate the wealth's
band gives on the tax already booked under named headings. `AreaValueLevy`: the property's area times a value per m²
by building kind and locality, then a table. `KmLevy`: money per kilometre on each vehicle a levy selects.

**Absent is not zero.** A levy whose list, record field, net wealth, building kind, locality or kilometres the line
does not give books **no charge** (`RecordLevy.charges_noList`, `recordLevyFamily_noRecords`,
`WealthLevy.charges_noWealth`, `wealthLevyFamily_noWealth`, `AreaValueLevy.charges_noProperty`, `KmLevy.charges_nil`)
and its notes list it: `"<oecd> <tax>: not computed: input absent (\"documents\")"`,
`(\"documents\"[2].\"termMonths\")`, `(\"netWealth\".\"liabilities\")`, `(\"property\".\"buildingKind\")`,
`(\"assets\"[1].\"km\")`, or `input unreadable (...: <value>)`.
-/

namespace TaxKernel.Global
open Lean

/-! ## Record lists -/

/-- The record lists a line may give. -/
inductive RecList where
  | documents | securitiesTrades | gambling | purchases
  deriving Repr, DecidableEq, Inhabited, BEq

namespace RecList

/-- The JSON key of the list. -/
def key : RecList → String
  | documents => "documents" | securitiesTrades => "securitiesTrades" | gambling => "gambling"
  | purchases => "purchases"

/-- The event label of a record's charge (`"document 2"`). -/
def label : RecList → String
  | documents => "document" | securitiesTrades => "securities trade" | gambling => "gambling"
  | purchases => "purchase"

def all : List RecList := [documents, securitiesTrades, gambling, purchases]

def ofKey? (s : String) : Option RecList := all.find? (·.key == s)
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem ofKey_key (l : RecList) : ofKey? l.key = some l := by cases l <;> rfl

/-- The values `"kind"` may take. -/
def kinds : RecList → List String
  | documents => ["receipt", "contract", "lease", "loan", "shareTransfer", "cheque", "bill", "insurancePolicy",
      "powerOfAttorney", "other"]
  | securitiesTrades => ["share", "bond", "fund", "other"]
  | gambling => ["lottery", "betting", "casino", "gamingMachine", "bingo", "raffle", "promotion", "online", "other"]
  | purchases => ["home", "realEstate", "land", "listedShares", "unlistedShares", "bonds", "deposits", "business",
      "pensionFund", "vehicle", "other"]

end RecList

/-- What a line says about one list. -/
inductive RecsRead where
  /-- no such key, or `null` -/
  | absent
  /-- not an array (shown as given) -/
  | bad (shown : String)
  | list (rs : List Json)
  deriving Inhabited

/-- Read one list of the line (its whole JSON, `CanonGlobal.raw`). -/
def readRecs (j : Json) (l : RecList) : RecsRead :=
  match propVal j l.key with
  | none => .absent
  | some (.arr a) => .list a.toList
  | some v => .bad v.compress
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem readRecs_absent (j : Json) (l : RecList) (h : propVal j l.key = none) : readRecs j l = .absent := by
  simp [readRecs, h]

/-- `"documents"[2]."termMonths"` -/
def recPath (l : RecList) (i : Nat) (k : String) : String :=
  "\"" ++ l.key ++ "\"[" ++ toString i ++ "].\"" ++ k ++ "\""

def listPath (l : RecList) : String := "\"" ++ l.key ++ "\""

/-- A `"kind"` value of the list (a text outside `RecList.kinds` is unreadable). -/
def readKindVal (l : RecList) (v : Json) : PropRead :=
  match v with
  | .str s => if l.kinds.contains s then .text s else .bad v.compress
  | _ => .bad v.compress

/-- A condition on a record. It names the record field it tests by the field's declared key (L057/L058, reviewer D3
2026-12-12: was the field's name as a String), and the key's declared kind must suit the test, which is decided when
the table is built (`by decide`): a text test only on a text, date or code key, a flag test only on a flag key, a
number test only on a number key. A misspelt field or a field of another kind no longer compiles. -/
inductive RecCond where
  /-- the record's text field is one of these -/
  | text (k : InputKey) (vs : List String) (_h : k.kind ∈ strKinds := by decide)
  /-- as `text`, a record without the field taken as `d` (a default the API states: `role` issuer or player, `side` buy) -/
  | textOr (k : InputKey) (vs : List String) (d : String) (_h : k.kind ∈ strKinds := by decide)
  /-- the record's boolean field is this -/
  | flag (k : InputKey) (b : Bool) (_h : k.kind ∈ boolKinds := by decide)
  /-- as `flag`, a record without the field taken as `d` (`onDemand`, `used`: false only where the statute says so) -/
  | flagOr (k : InputKey) (b : Bool) (d : Bool) (_h : k.kind ∈ boolKinds := by decide)
  /-- the record's number is at most this -/
  | atMost (k : InputKey) (x : Int) (_h : k.kind ∈ intKinds := by decide)
  /-- the record's number is above this -/
  | above (k : InputKey) (x : Int) (_h : k.kind ∈ intKinds := by decide)
  deriving Repr

instance : Inhabited RecCond := ⟨.flag ⟨"", .flag, "", .no, false⟩ false⟩

/-- The declared key a condition reads. -/
def RecCond.key : RecCond → InputKey
  | .text k _ _ | .textOr k _ _ _ | .flag k _ _ | .flagOr k _ _ _ | .atMost k _ _ | .above k _ _ => k

def textIn (vs : List String) (r : PropRead) : Bool :=
  match r with
  | .text s => vs.contains s
  | _ => false

def RecCond.eval (l : RecList) (r : Json) (i : Nat) : RecCond → CondRes
  | .text k vs _ => CondRes.ofRead (recPath l i k.name) (readKey r k.name readStrVal) (textIn vs)
  | .textOr k vs d _ =>
    match readKey r k.name readStrVal with
    | .absent => if vs.contains d then .holds else .fails
    | x => CondRes.ofRead (recPath l i k.name) x (textIn vs)
  | .flag k b _ => CondRes.ofRead (recPath l i k.name) (readKey r k.name readBoolVal) fun x =>
      match x with
      | .flag y => y == b
      | _ => false
  | .flagOr k b d _ =>
    match readKey r k.name readBoolVal with
    | .absent => if d == b then .holds else .fails
    | x => CondRes.ofRead (recPath l i k.name) x fun x =>
      match x with
      | .flag y => y == b
      | _ => false
  | .atMost k x _ => CondRes.ofRead (recPath l i k.name) (readKey r k.name readNumVal) fun y =>
      match y with
      | .num a => decide (a ≤ x)
      | _ => false
  | .above k x _ => CondRes.ofRead (recPath l i k.name) (readKey r k.name readNumVal) fun y =>
      match y with
      | .num a => decide (x < a)
      | _ => false

/-- What a record levy is charged on. -/
inductive RecBase where
  /-- nothing: a fixed stamp -/
  | none
  /-- a number of the record (`amount`, `value`, `stakes`, `winnings`, `price`, `assessed`) -/
  | field (k : String)
  /-- the highest of these numbers (each must be given): the price, not below the assessed value -/
  | maxOf (ks : List String)
  deriving Repr, Inhabited

/-- One number of a record, given and readable. -/
def recNum (l : RecList) (r : Json) (i : Nat) (k : String) : Except String Int :=
  match readKey r k readNumVal with
  | .num a => .ok a
  | .bad v => .error (badWhy (recPath l i k) v)
  | _ => .error (absentWhy (recPath l i k))

def RecBase.read (b : RecBase) (l : RecList) (r : Json) (i : Nat) : Except String Int :=
  match b with
  | .none => .ok 0
  | .field k => recNum l r i k
  | .maxOf ks => ks.foldl (fun acc k => match acc, recNum l r i k with
      | .ok a, .ok c => .ok (max a c)
      | .error e, _ => .error e
      | _, .error e => .error e) (.ok 0)

/-- A number of a record that has a default when absent (`count`, `sheets`). -/
def recNumOr (l : RecList) (r : Json) (i : Nat) (k : String) (d : Int) : Except String Int :=
  match readKey r k readNumVal with
  | .absent => .ok d
  | .num a => .ok a
  | .bad v => .error (badWhy (recPath l i k) v)
  | _ => .error (badWhy (recPath l i k) "?")

/-- A record computed: its base, how many identical instruments, sheets, months.

Units and periods (L065, reviewer D2): `base` is one instrument's amount in money units for one month when the levy
counts months (`relieved` multiplies the relieved base by `months`), otherwise for the record as a whole; `count`
multiplies the charge per instrument; `sheets` multiplies only a per-sheet fixed duty (`perSheet`); `months` is a
number of months (1 when the levy has no period). -/
structure RecGo where
  /-- one instrument's amount (money units), per month when `months` counts -/
  base : Int
  /-- identical instruments (the charge is multiplied) -/
  count : Int := 1
  /-- sheets (only a per-sheet fixed duty is multiplied) -/
  sheets : Int := 1
  /-- months the base is charged for -/
  months : Int := 1
  deriving Repr, DecidableEq, Inhabited, BEq

/-- The outcome for one levy and one record. -/
inductive RecStatus where
  | skip
  | note (why : String)
  | go (x : RecGo)
  deriving Repr, DecidableEq, Inhabited, BEq

/-- A tax on each record of one list. -/
structure RecordLevy where
  list : RecList
  oecd : Oecd := .transactions
  /-- the statute's name of the tax -/
  tax : String
  /-- the record's `"kind"` is one of these (`[]`: any record) -/
  kinds : List String := []
  /-- every condition must hold -/
  conds : List RecCond := []
  base : RecBase := .field "amount"
  /-- the share of the base taxed, `ratioNum / ratioDen`, then less `exempt` -/
  ratioNum : Int := 1
  ratioDen : Int := 1
  exempt : Int := 0
  /-- only a record whose base is above this is taxed (−1: every record): a threshold, not a deduction -/
  above : Int := -1
  rate : PropRate := {}
  /-- a fixed amount per instrument, added to the rate's amount -/
  fixed : Int := 0
  /-- `fixed` per sheet (`"sheets"`, 1 when not given) -/
  perSheet : Bool := false
  /-- > 0: the rate is per month of `"termMonths"` (given in started months), at most this many months -/
  perMonth : Nat := 0
  /-- at most this per instrument (−1: no cap) -/
  cap : Int := -1
  /-- the levy applies to records dated `validFrom <= date < validTo` (`""`: open); an undated record is computed only
  when the window holds the whole year -/
  validFrom : Option CalDay := none
  validTo : Option CalDay := none
  /-- a case the model does not price: never charged, listed with this reason when it applies -/
  unpriced : Option String := none
  entity : Option EntityKind := none
  level : Level := .central
  bearer : Bearer := .entity
  statute : String := ""
  deriving Inhabited

namespace RecordLevy

def forEntity (l : RecordLevy) (g : CanonGlobal) : Bool :=
  match l.entity with
  | none => true
  | some k => g.entity == k

def head (l : RecordLevy) : String := l.oecd.code ++ " " ++ l.tax

def openWindow (l : RecordLevy) : Bool := l.validFrom.isNone && l.validTo.isNone

/-- Days of `year` inside the window. -/
def windowDays (l : RecordLevy) (year : Nat) : Nat := endDayOf year l.validTo - startDayOf year l.validFrom

def kindRes (l : RecordLevy) (r : Json) (i : Nat) : CondRes :=
  if l.kinds.isEmpty then .holds else
  CondRes.ofRead (recPath l.list i "kind") (readKey r TaxKernel.K.«kind».name (readKindVal l.list)) (textIn l.kinds)

def condsRes (l : RecordLevy) (r : Json) (i : Nat) : CondRes :=
  CondRes.all (l.kindRes r i :: l.conds.map (·.eval l.list r i))

/-- The record's date: its `"date"`, else the line's `"date"`; `none` when neither gives one. -/
def recDate (j r : Json) : Option String :=
  match readKey r TaxKernel.K.«date».name readDateVal with
  | .text s => some s
  | _ =>
    let d := TaxKernel.K.«date».str j
    if (parseIsoDate d).isSome then some d else none

/-- The date against the year and the window, as `TransferLevy.dateRes`. -/
def dateRes (l : RecordLevy) (g : CanonGlobal) (r : Json) (i : Nat) : CondRes :=
  match readKey r TaxKernel.K.«date».name readDateVal with
  | .bad v => .unknown (badWhy (recPath l.list i "date") v)
  | _ =>
    match recDate g.raw r with
    | some d =>
      match parseIsoDate d with
      | some (y, day) =>
        if y != g.year then .unknown s!"{l.list.label} {i} dated {d} is outside {g.year}"
        else if l.openWindow || (decide (startDayOf g.year l.validFrom ≤ day) && decide (day < endDayOf g.year l.validTo))
          then .holds else .fails
      | none => .fails
    | none =>
      if l.openWindow || l.windowDays g.year == daysInYear g.year then .holds
      else if l.windowDays g.year == 0 then .fails
      else .unknown (absentWhy (recPath l.list i "date"))

/-- The months the rate is charged for (1 unless `perMonth`). -/
def monthsRead (l : RecordLevy) (r : Json) (i : Nat) : Except String Int :=
  if l.perMonth = 0 then .ok 1 else
  match readKey r TaxKernel.K.«termMonths».name readNumVal with
  | .num a => .ok (min (max a 1) l.perMonth)
  | .bad v => .error (badWhy (recPath l.list i "termMonths") v)
  | _ => .error (absentWhy (recPath l.list i "termMonths"))

/-- Base, count, sheets and months, each given and readable. -/
def goRead (l : RecordLevy) (r : Json) (i : Nat) : Except String RecGo := do
  let b ← l.base.read l.list r i
  let c ← recNumOr l.list r i "count" 1
  let s ← if l.perSheet then recNumOr l.list r i "sheets" 1 else pure 1
  let m ← l.monthsRead r i
  pure { base := b, count := c, sheets := s, months := m }

/-- One record: kind and conditions (a failing one: the levy does not apply), year and window, other conditions,
then the base and its threshold. -/
def statusAt (l : RecordLevy) (g : CanonGlobal) (r : Json) (i : Nat) : RecStatus :=
  if l.forEntity g then
    let c := l.condsRes r i
    if c == .fails then .skip else
    match l.dateRes g r i with
    | .fails => .skip
    | .unknown why => .note why
    | .holds =>
      match c with
      | .unknown why => .note why
      | _ =>
        match l.unpriced with
        | some why => .note why
        | none =>
          match l.goRead r i with
          | .error why => .note why
          | .ok x => if decide (x.base ≤ l.above) then .skip else .go x
  else .skip

/-- The base taxed by the rate: relieved, times the months. -/
def relieved (l : RecordLevy) (x : RecGo) (b : Int) : Int := relieveProp l.ratioNum l.ratioDen l.exempt b * x.months

/-- The amount for one instrument, capped. -/
def one (l : RecordLevy) (x : RecGo) (rb : Int) : Int :=
  let d := l.fixed * (if l.perSheet then x.sheets else 1) + l.rate.due rb
  if l.cap < 0 then d else min d l.cap

def chargeAt (l : RecordLevy) (g : CanonGlobal) (r : Json) (i : Nat) : Option Charge :=
  match l.statusAt g r i with
  | .go x => some (charge l.oecd l.tax x.base (l.relieved x) (fun rb => x.count * l.one x rb)
      (event := s!"{l.list.label} {i}") (level := l.level) (bearer := l.bearer) (statute := l.statute))
  | _ => none

def charges (l : RecordLevy) (g : CanonGlobal) : List Charge :=
  match readRecs g.raw l.list with
  | .list rs => rs.zipIdx.filterMap fun (r, k) => l.chargeAt g r (k + 1)
  | _ => []

/-- The `unsupported` lines: the list absent or unreadable (when the levy may apply in the year), and each record the
levy may apply to but does not compute. -/
def notes (l : RecordLevy) (g : CanonGlobal) : List String :=
  if l.forEntity g then
    match readRecs g.raw l.list with
    | .list rs => rs.zipIdx.filterMap fun (r, k) =>
        match l.statusAt g r (k + 1) with
        | .note why => some (l.head ++ ": not computed: " ++ why)
        | _ => none
    | .absent => if 0 < l.windowDays g.year then [l.head ++ ": not computed: " ++ absentWhy (listPath l.list)] else []
    | .bad v => if 0 < l.windowDays g.year then [l.head ++ ": not computed: " ++ badWhy (listPath l.list) v] else []
  else []

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **No list given: no charge.** -/
theorem charges_absent (l : RecordLevy) (g : CanonGlobal) (h : readRecs g.raw l.list = .absent) : l.charges g = [] := by
  simp [charges, h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem charges_noList (l : RecordLevy) (g : CanonGlobal) (h : propVal g.raw l.list.key = none) : l.charges g = [] :=
  charges_absent l g (readRecs_absent g.raw l.list h)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **No list given: a levy that may apply in the year is listed, naming the list.** -/
theorem notes_absent (l : RecordLevy) (g : CanonGlobal) (h : readRecs g.raw l.list = .absent)
    (he : l.forEntity g = true) (hw : 0 < l.windowDays g.year) :
    l.notes g = [l.head ++ ": not computed: " ++ absentWhy (listPath l.list)] := by
  simp [notes, he, h, hw]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- At most one charge per record. -/
theorem charges_length_le (l : RecordLevy) (g : CanonGlobal) (rs : List Json) (h : readRecs g.raw l.list = .list rs) :
    (l.charges g).length ≤ rs.length := by
  simp only [charges, h]
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A computed record: one charge, its due `count ×` the capped amount on the relieved base. -/
theorem chargeAt_go (l : RecordLevy) (g : CanonGlobal) (r : Json) (i : Nat) (x : RecGo) (h : l.statusAt g r i = .go x) :
    (l.chargeAt g r i).map (·.due) = some (x.count * l.one x (l.relieved x x.base)) := by
  simp [chargeAt, h, charge, appliedCredit, pos]
  generalize x.count * l.one x (l.relieved x x.base) = q
  omega

end RecordLevy

/-- Every levy's charges. -/
def recordLevyCharges (ls : List RecordLevy) (g : CanonGlobal) : List Charge := ls.flatMap (·.charges g)

/-- One family for the record levies of a model (covers their headings). -/
def recordLevyFamily (name : String) (ls : List RecordLevy) : Family :=
  { name, covers := (ls.map (·.oecd)).eraseDups, run := fun _ g _ => recordLevyCharges ls g }

/-- The `unsupported` lines of the levies that may apply but are not computed. -/
def recordLevyNotes (ls : List RecordLevy) (g : CanonGlobal) : List String := (ls.flatMap (·.notes g)).eraseDups

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A line without the levies' lists books no record charge.** -/
theorem recordLevyFamily_noRecords (name : String) (ls : List RecordLevy) (g : CanonGlobal) (args : List String)
    (prior : List Charge) (h : ∀ l ∈ ls, propVal g.raw l.list.key = none) :
    (recordLevyFamily name ls).run args g prior = [] := by
  show recordLevyCharges ls g = []
  unfold recordLevyCharges
  exact propFlatMap_nil_of ls _ (fun l hl => l.charges_noList g (h l hl))

/-! ## Net wealth -/

/-- What a wealth levy is charged on. -/
inductive WealthBase where
  /-- `"net"`, else `"assets"` − `"liabilities"` -/
  | net
  /-- `"assets"` -/
  | assets
  deriving Repr, DecidableEq, Inhabited, BEq

def wealthPath (k : String) : String := "\"netWealth\".\"" ++ k ++ "\""

/-- The net wealth (or the assets) of the line: `.error` with the reason when absent or unreadable. -/
def readNetWealth (j : Json) (b : WealthBase) : Except String Int :=
  match propVal j TaxKernel.K.«netWealth».name with
  | none => .error (absentWhy "\"netWealth\"")
  | some (.obj kvs) =>
    let o := Json.obj kvs
    let num (k : String) : PropRead := readKey o k readNumVal
    match b with
    | .assets =>
      match num "assets" with
      | .num a => .ok a
      | .bad v => .error (badWhy (wealthPath "assets") v)
      | _ => .error (absentWhy (wealthPath "assets"))
    | .net =>
      match propVal o TaxKernel.K.«net».name with
      | some (.num n) => .ok (numToInt n)
      | some v => .error (badWhy (wealthPath "net") v.compress)
      | none =>
        match num "assets", num "liabilities" with
        | .num a, .num d => .ok (a - d)
        | .bad v, _ => .error (badWhy (wealthPath "assets") v)
        | _, .bad v => .error (badWhy (wealthPath "liabilities") v)
        | .num _, _ => .error (absentWhy (wealthPath "liabilities"))
        | _, _ => .error (absentWhy (wealthPath "net"))
  | some v => .error (badWhy "\"netWealth\"" v.compress)
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem readNetWealth_absent (j : Json) (b : WealthBase) (h : propVal j TaxKernel.K.«netWealth».name = none) :
    readNetWealth j b = .error (absentWhy "\"netWealth\"") := by
  simp [readNetWealth, h]

/-- A tax on the net wealth (or the assets), or a surcharge by its band. -/
structure WealthLevy where
  oecd : Oecd := .wealth
  tax : String
  base : WealthBase := .net
  ratioNum : Int := 1
  ratioDen : Int := 1
  exempt : Int := 0
  rate : PropRate := {}
  /-- a surcharge: the band of `rate` the relieved base falls in (whole bands) gives `fixed` + its rate on the tax
  already booked under these headings (BD: a surcharge on the income tax by net wealth); `[]`: the table on the base -/
  onTaxOf : List Oecd := []
  unpriced : Option String := none
  entity : Option EntityKind := none
  level : Level := .central
  bearer : Bearer := .entity
  statute : String := ""
  deriving Inhabited

namespace WealthLevy

def forEntity (l : WealthLevy) (g : CanonGlobal) : Bool :=
  match l.entity with
  | none => true
  | some k => g.entity == k

def head (l : WealthLevy) : String := l.oecd.code ++ " " ++ l.tax

def status (l : WealthLevy) (g : CanonGlobal) : PropStatus :=
  if l.forEntity g then
    match l.unpriced with
    | some why => .note why
    | none =>
      match readNetWealth g.raw l.base with
      | .ok a => .go a
      | .error why => .note why
  else .skip

def relieved (l : WealthLevy) (a : Int) : Int := relieveProp l.ratioNum l.ratioDen l.exempt a

/-- The tax booked under `onTaxOf` before this family. -/
def priorTax (l : WealthLevy) (prior : List Charge) : Int :=
  (prior.filter (fun c => l.onTaxOf.contains c.oecd)).foldl (fun s c => s + c.due) 0

/-- The surcharge on `t` for a relieved base `b`. -/
def surcharge (l : WealthLevy) (b t : Int) : Int :=
  let x := (wholeBandLo l.rate.bands b).1
  max l.rate.minimum (x.fixed + divR .down (pos t * x.rateNum) l.rate.rateDen)

def charges (l : WealthLevy) (g : CanonGlobal) (prior : List Charge) : List Charge :=
  match l.status g with
  | .go a =>
    if l.onTaxOf.isEmpty then
      [charge l.oecd l.tax a l.relieved l.rate.due (event := "netWealth") (level := l.level) (bearer := l.bearer)
        (statute := l.statute)]
    else
      [charge l.oecd l.tax (l.priorTax prior) (fun t => t) (l.surcharge (l.relieved a)) (event := "netWealth")
        (level := l.level) (bearer := l.bearer) (statute := l.statute)]
  | _ => []

def note? (l : WealthLevy) (g : CanonGlobal) : Option String :=
  match l.status g with
  | .note why => some (l.head ++ ": not computed: " ++ why)
  | _ => none
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem status_noWealth (l : WealthLevy) (g : CanonGlobal) (h : propVal g.raw TaxKernel.K.«netWealth».name = none) (a : Int) :
    l.status g ≠ .go a := by
  have hr := readNetWealth_absent g.raw l.base h
  unfold status
  split
  · split
    · simp
    · rw [hr]; simp
  · simp

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **No `"netWealth"`: no charge.** -/
theorem charges_noWealth (l : WealthLevy) (g : CanonGlobal) (prior : List Charge)
    (h : propVal g.raw TaxKernel.K.«netWealth».name = none) : l.charges g prior = [] := by
  unfold charges
  split
  · rename_i a ha
    exact absurd ha (status_noWealth l g h a)
  · rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **No `"netWealth"`: a priced levy is listed as not computed.** -/
theorem note_noWealth (l : WealthLevy) (g : CanonGlobal) (h : propVal g.raw TaxKernel.K.«netWealth».name = none)
    (he : l.forEntity g = true) (hu : l.unpriced = none) :
    l.note? g = some (l.head ++ ": not computed: " ++ absentWhy "\"netWealth\"") := by
  have hr := readNetWealth_absent g.raw l.base h
  simp [note?, status, he, hu, hr]

end WealthLevy

def wealthLevyFamily (name : String) (ls : List WealthLevy) : Family :=
  { name, covers := (ls.map (·.oecd)).eraseDups, run := fun _ g prior => ls.flatMap (·.charges g prior) }

def wealthLevyNotes (ls : List WealthLevy) (g : CanonGlobal) : List String := (ls.filterMap (·.note? g)).eraseDups

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A line without `"netWealth"` books no wealth charge.** -/
theorem wealthLevyFamily_noWealth (name : String) (ls : List WealthLevy) (g : CanonGlobal) (args : List String)
    (prior : List Charge) (h : propVal g.raw TaxKernel.K.«netWealth».name = none) : (wealthLevyFamily name ls).run args g prior = [] :=
  propFlatMap_nil_of ls _ (fun l _ => l.charges_noWealth g prior h)

/-! ## Property: building kind and locality (value per m²) -/

def readPropLocality (j : Json) (dl : Option String) : PropRead :=
  match readProp j "locality" readStrVal, dl with
  | .absent, some d => .text d
  | r, _ => r

/-- A recurrent tax on the property's area times a value per m² by building kind and locality. -/
structure AreaValueLevy where
  oecd : Oecd := .propertyRecurrent
  tax : String
  area : PropNum := .builtArea
  /-- (building kind, locality, value per m² × `valueDen`); `""` matches any; the first row that matches applies -/
  values : List (String × String × Int) := []
  valueDen : Int := 1
  ratioNum : Int := 1
  ratioDen : Int := 1
  exempt : Int := 0
  rate : PropRate := {}
  conds : List PropCond := []
  /-- the locality taken when the line gives none (the model's reference locality), said in the statute -/
  defaultLocality : Option String := none
  unpriced : Option String := none
  entity : Option EntityKind := none
  level : Level := .local
  bearer : Bearer := .entity
  statute : String := ""
  deriving Inhabited

namespace AreaValueLevy

def forEntity (l : AreaValueLevy) (g : CanonGlobal) : Bool :=
  match l.entity with
  | none => true
  | some k => g.entity == k

def rowFor (l : AreaValueLevy) (k loc : String) : Option (String × String × Int) :=
  l.values.find? fun (k', l', _) => (k' == "" || k' == k) && (l' == "" || l' == loc)

/-- The value per m² × `valueDen` for the line's building kind and locality. -/
def valueRead (l : AreaValueLevy) (g : CanonGlobal) : Except String Int :=
  match readProp g.raw "buildingKind" readStrVal, readPropLocality g.raw l.defaultLocality with
  | .text k, .text loc =>
    match l.rowFor k loc with
    | some (_, _, v) => .ok v
    | none => .error s!"no value per m2 for buildingKind \"{k}\" in locality \"{loc}\""
  | .bad x, _ => .error (badWhy (propPath "buildingKind") x)
  | .text _, .bad x => .error (badWhy (propPath "locality") x)
  | .text _, _ => .error (absentWhy (propPath "locality"))
  | _, _ => .error (absentWhy (propPath "buildingKind"))

def status (l : AreaValueLevy) (g : CanonGlobal) : PropStatus :=
  if l.forEntity g then
    match CondRes.all (l.conds.map (·.eval g.raw none)) with
    | .fails => .skip
    | .unknown why => .note why
    | .holds =>
      match l.unpriced with
      | some why => .note why
      | none =>
        match l.valueRead g with
        | .error why => .note why
        | .ok v =>
          match readPropNum g.raw l.area with
          | .num a => .go (divR .down (a * v) l.valueDen)
          | .bad x => .note (badWhy (propPath l.area.key) x)
          | _ => .note (absentWhy (propPath l.area.key))
  else .skip

def localityNote (l : AreaValueLevy) (g : CanonGlobal) : String :=
  match readProp g.raw "locality" readStrVal, l.defaultLocality with
  | .absent, some d => s!"; \"property\".\"locality\" not given: taken as {d}"
  | _, _ => ""

def charges (l : AreaValueLevy) (g : CanonGlobal) : List Charge :=
  match l.status g with
  | .go a => [charge l.oecd l.tax a (relieveProp l.ratioNum l.ratioDen l.exempt) l.rate.due (event := "property")
      (level := l.level) (bearer := l.bearer) (statute := l.statute ++ l.localityNote g)]
  | _ => []

def note? (l : AreaValueLevy) (g : CanonGlobal) : Option String :=
  match l.status g with
  | .note why => some (l.oecd.code ++ " " ++ l.tax ++ ": not computed: " ++ why)
  | _ => none
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem valueRead_noProperty (l : AreaValueLevy) (g : CanonGlobal) (h : propObj? g.raw = none) :
    l.valueRead g = .error (absentWhy (propPath "buildingKind")) := by
  have hk : readProp g.raw "buildingKind" readStrVal = .absent := readProp_noProperty g.raw h _ _
  simp [valueRead, hk]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem status_noProperty (l : AreaValueLevy) (g : CanonGlobal) (h : propObj? g.raw = none) (a : Int) :
    l.status g ≠ .go a := by
  have hv := valueRead_noProperty l g h
  unfold status
  split
  · split
    · simp
    · simp
    · split
      · simp
      · rw [hv]; simp
  · simp

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **No `"property"`: no charge.** -/
theorem charges_noProperty (l : AreaValueLevy) (g : CanonGlobal) (h : propObj? g.raw = none) : l.charges g = [] := by
  unfold charges
  split
  · rename_i a ha
    exact absurd ha (status_noProperty l g h a)
  · rfl

end AreaValueLevy

def areaValueFamily (name : String) (ls : List AreaValueLevy) : Family :=
  { name, covers := (ls.map (·.oecd)).eraseDups, run := fun _ g _ => ls.flatMap (·.charges g) }

def areaValueNotes (ls : List AreaValueLevy) (g : CanonGlobal) : List String := (ls.filterMap (·.note? g)).eraseDups
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem areaValueFamily_noProperty (name : String) (ls : List AreaValueLevy) (g : CanonGlobal) (args : List String)
    (prior : List Charge) (h : propObj? g.raw = none) : (areaValueFamily name ls).run args g prior = [] :=
  propFlatMap_nil_of ls _ (fun l _ => l.charges_noProperty g h)

/-! ## Vehicles: kilometres driven -/

/-- The entity's vehicles (as `CanonGlobal.vehicles`) with their record and its JSON path. -/
def vehicleRecords (g : CanonGlobal) : List (Vehicle × Json × String) :=
  (g.assets.zipIdx.filter fun (a, _) => a.kind == .vehicle).map (fun (a, i) =>
      (Vehicle.ofJson (assetJson g i) g.year (value := a.value) (region := a.region) (person := a.person)
        (source := s!"asset {i + 1}") (origin := .asset (i + 1)), assetJson g i, s!"\"assets\"[{i + 1}]"))
  ++ (if g.entity == .company then
        let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Json.null
        (TaxKernel.K.«vehicles».arr cj).toList.zipIdx.map fun (j, k) =>
          (Vehicle.ofJson j g.year (kindKey := "kind") (source := s!"company vehicle {k + 1}") (origin := .companyVehicle (k + 1)), j,
            s!"\"company\".\"vehicles\"[{k + 1}]")
      else [])

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The vehicles are those of `CanonGlobal.vehicles`. -/
theorem vehicleRecords_vehicles (g : CanonGlobal) : (vehicleRecords g).map (·.1) = g.vehicles := by
  cases hc : (g.entity == EntityKind.company) <;> simp [vehicleRecords, CanonGlobal.vehicles, hc, Function.comp_def] <;> rfl

/-- A charge per kilometre on each vehicle the levy selects. -/
structure KmLevy where
  oecd : Oecd := .useOfGoods
  tax : String
  /-- vehicle kinds (`[]`: any; L057, reviewer D9: `VehicleKind`, was text) -/
  kinds : List VehicleKind := []
  /-- fuels (`[]`: any; a vehicle whose fuel is not given is listed) -/
  fuels : List VehicleFuel := []
  /-- attribute ranges `lo ≤ x ≤ hi` (`hi < 0`: open), as `VehicleTax.when` -/
  when : List (VehicleAttr × Int × Int) := []
  /-- money per km: `rateNum / rateDen` -/
  rateNum : Int := 0
  rateDen : Int := 1
  /-- the levy applies on `validFrom <= date < validTo` (`""`: open; an undated line pays the window's share of the
  year's kilometres by days, a dated line in full inside the window), as `FlowLevy` -/
  validFrom : Option CalDay := none
  validTo : Option CalDay := none
  unpriced : Option String := none
  entity : Option EntityKind := none
  level : Level := .central
  bearer : Bearer := .entity
  statute : String := ""
  deriving Inhabited

namespace KmLevy

def forEntity (l : KmLevy) (g : CanonGlobal) : Bool :=
  match l.entity with
  | none => true
  | some k => g.entity == k

def head (l : KmLevy) : String := l.oecd.code ++ " " ++ l.tax

def openWindow (l : KmLevy) : Bool := l.validFrom.isNone && l.validTo.isNone

def windowDays (l : KmLevy) (year : Nat) : Nat := endDayOf year l.validTo - startDayOf year l.validFrom

def applies (l : KmLevy) (year : Nat) (date : String) : Bool :=
  l.openWindow ||
    match dayOfYear? year date with
    | some d => decide (startDayOf year l.validFrom ≤ d) && decide (d < endDayOf year l.validTo)
    | none => decide (0 < l.windowDays year)

def share (l : KmLevy) (year : Nat) (date : String) (a : Int) : Int :=
  if l.openWindow || (dayOfYear? year date).isSome then a else scaleDays a (l.windowDays year) (daysInYear year)

def shareNote (l : KmLevy) (year : Nat) (date : String) : String :=
  if l.openWindow || (dayOfYear? year date).isSome || l.windowDays year == daysInYear year then "" else
    s!"; {l.windowDays year}/{daysInYear year} of the year's kilometres"

/-- One vehicle: kind, fuel and ranges (failing: not this levy), then the kilometres. -/
def statusAt (l : KmLevy) (g : CanonGlobal) (v : Vehicle) (j : Json) (path : String) : PropStatus :=
  if !(l.forEntity g && l.applies g.year (TaxKernel.K.«date».str g.raw)) then .skip
  else if !(l.kinds.isEmpty || l.kinds.contains v.kind) then .skip
  else if !l.fuels.isEmpty && v.fuel == .unknown then .note (absentWhy (path ++ ".\"fuel\""))
  else if !(l.fuels.isEmpty || l.fuels.contains v.fuel) then .skip
  else
    let miss := l.when.find? fun (a, _, _) => (v.attr? g.year a).isNone
    let out := l.when.any fun (a, lo, hi) =>
      match v.attr? g.year a with
      | some x => decide (x < lo) || (decide (0 ≤ hi) && decide (hi < x))
      | none => false
    if out then .skip else
    match miss with
    | some (a, _, _) => .note (absentWhy (path ++ ".\"" ++ a.name ++ "\""))
    | none =>
      match l.unpriced with
      | some why => .note why
      | none =>
        match readKey j TaxKernel.K.«km».name readNumVal with
        | .num k => .go k
        | .bad x => .note (badWhy (path ++ ".\"km\"") x)
        | _ => .note (absentWhy (path ++ ".\"km\""))

def charges (l : KmLevy) (g : CanonGlobal) : List Charge :=
  let date := TaxKernel.K.«date».str g.raw
  (vehicleRecords g).zipIdx.filterMap fun ((v, j, p), k) =>
    match l.statusAt g v j p with
    | .go km => some (charge l.oecd l.tax km (l.share g.year date) (fun s => divR .down (s * l.rateNum) l.rateDen)
        (event := s!"vehicle {k + 1} ({v.source})") (level := l.level) (bearer := l.bearer)
        (statute := l.statute ++ l.shareNote g.year date))
    | _ => none

def notes (l : KmLevy) (g : CanonGlobal) : List String :=
  (vehicleRecords g).filterMap fun (v, j, p) =>
    match l.statusAt g v j p with
    | .note why => some (l.head ++ ": not computed: " ++ why)
    | _ => none

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **No vehicle, no charge.** -/
theorem charges_nil (l : KmLevy) (g : CanonGlobal) (h : vehicleRecords g = []) : l.charges g = [] := by
  simp [charges, h]

end KmLevy

def kmLevyFamily (name : String) (ls : List KmLevy) : Family :=
  { name, covers := (ls.map (·.oecd)).eraseDups, run := fun _ g _ => ls.flatMap (·.charges g) }

def kmLevyNotes (ls : List KmLevy) (g : CanonGlobal) : List String := (ls.flatMap (·.notes g)).eraseDups

def kernelVersionRecords : String := "TaxKernel 2.16.0 (2026-11-23)"

end TaxKernel.Global
