import TaxKernel.Global
import TaxKernel.Global2.Basket
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# TaxKernel.Global2.Property (2.15.0, 2026-11-23): property facts, for recurrent property taxes (4100) and property
transfer and stamp duties (4400)

Optional inputs, **absent by default**. A `--global` line may carry a top-level object `"property"`: one immovable
property of the entity (its values, areas, use and zone) and the transfers of it the entity took part in. Amounts in
whole units of the model's currency, areas in whole m² (a JSON number is read half up, as every other amount).

| key | meaning |
|---|---|
| `marketValue` | what the property would sell for |
| `assessedValue` | the value a tax assessment gives it (assessed, fiscal, declared or appraised value) |
| `cadastralValue` | the value the cadastre or land register gives it |
| `rentalValue` | its annual rental value (the rent it fetches or would fetch in a year) |
| `landArea` | the land's area, m² |
| `builtArea` | the buildings' floor area, m² |
| `rooms` | the number of rooms |
| `use` | `"residential"`, `"commercial"`, `"industrial"`, `"agricultural"` or `"vacant"` (land without buildings) |
| `zone` | a zone, municipality or district code, as the model names them (a free string: `"CABA"`, `"urban"`) |
| `ownerOccupied` | `true` when the entity lives in it as its home |
| `transfers` | the transfers of the property in which the entity took part, a list of objects: `price`, `date` (`"YYYY-MM-DD"`; else the line's `"date"`), `buyerType` (a free string: `"individual"`, `"company"`, `"nonResident"`), `firstHome`, `newBuild` (`true` / `false`), `role` (`"buyer"`, the default: the entity acquired the property, or `"seller"`) |

`{"id": "h1", "year": 2026, ..., "property": {"marketValue": 250000000, "use": "residential", "zone": "CABA",
  "ownerOccupied": true, "transfers": [{"price": 250000000, "date": "2026-03-10", "firstHome": true}]}}`

A key that is absent (or `null`) is **absent**; a value of the wrong kind (a number < 0, a use outside the list, a date
that is not `YYYY-MM-DD`) is **unreadable**. Nothing in the kernel before 2.15.0 and no model reads `"property"`, so
every existing output is unchanged (two-kernel check `global/kcheck215/compat215.json`). The `"property"` object is
independent of the entity's `assets` (which the families built before 2.15.0 read).

`PropertyLevy` (4100 by default): a rate table (`PropRate`: marginal bands, or whole-base bands with fixed amounts and a
rate on the whole base or on the excess over the band's lower limit; a
common `rateDen`, so 2 per mil is `rateNum := 2, rateDen := 1000`; a minimum) on one fact of the property (`base`), after
a ratio and an exempt amount, under conditions on the use, the zone, owner occupation and the size of a fact
(`PropCond`). `TransferLevy` (4400 by default): the same on each transfer (`base`: the price, a fact, or the highest of
the price and some facts), with conditions on the transfer (first home, new build, buyer type, price) and its date
(`validFrom <= date < validTo`), borne by the buyer or the seller. A case the model does not price is a levy with
`unpriced := some reason`: never charged, listed with the reason whenever it applies.

**Absent is not zero.** A levy whose fact, condition or transfer the line does not give books **no charge**; when it
may apply (no condition fails), `propertyLevyNotes` lists it: `"<oecd> <tax>: not computed: input absent
(\"property\".\"marketValue\")"` (or `input unreadable (...)`, `(\"property\".\"transfers\"[1].\"price\")`, or the
`unpriced` reason). A given value, 0 included, is computed. A model adds both:
`families := [..., propertyLevyFamily name levies transferLevies]`,
`unsupported := fun _ g => ... ++ propertyLevyNotes levies transferLevies g`.

Theorems: `readProp_noProperty`, `readTransfers_noProperty`, `PropertyLevy.charges_noProperty` (no `"property"`: no
charge), `TransferLevy.charges_noTransfers`, `propertyLevyFamily_noProperty` (a line without `"property"` books nothing),
`PropertyLevy.note_noProperty` (... and an unconditional levy is listed), `TransferLevy.notes_noProperty`,
`PropertyLevy.charges_length_le`, `PropertyLevy.charges_go` (a computed levy: one charge, due = the table on the
relieved base), `PropRate.due_flat` (one open band: base × rate, rounded down), `PropNum.ofKey_key`, `PropUse.ofKey_key`.
-/

namespace TaxKernel.Global
open Lean

/-! ## Facts -/

/-- The number facts of a `"property"` object. -/
inductive PropNum where
  | marketValue | assessedValue | cadastralValue | rentalValue | landArea | builtArea | rooms
  deriving Repr, DecidableEq, Inhabited, BEq

namespace PropNum
/-- The JSON key of the fact. -/
def key : PropNum → String
  | marketValue => "marketValue" | assessedValue => "assessedValue" | cadastralValue => "cadastralValue"
  | rentalValue => "rentalValue" | landArea => "landArea" | builtArea => "builtArea" | rooms => "rooms"

def all : List PropNum := [marketValue, assessedValue, cadastralValue, rentalValue, landArea, builtArea, rooms]

def ofKey? (s : String) : Option PropNum := all.find? (·.key == s)
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem ofKey_key (f : PropNum) : ofKey? f.key = some f := by cases f <;> rfl
end PropNum

/-- The use of the property. -/
inductive PropUse where
  | residential | commercial | industrial | agricultural | vacant
  deriving Repr, DecidableEq, Inhabited, BEq

namespace PropUse
def key : PropUse → String
  | residential => "residential" | commercial => "commercial" | industrial => "industrial"
  | agricultural => "agricultural" | vacant => "vacant"

def all : List PropUse := [residential, commercial, industrial, agricultural, vacant]

def ofKey? (s : String) : Option PropUse := all.find? (·.key == s)
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem ofKey_key (u : PropUse) : ofKey? u.key = some u := by cases u <;> rfl
end PropUse

/-- What a line says about one fact. -/
inductive PropRead where
  /-- no `"property"` object, no such key, or `null` -/
  | absent
  /-- a value of the wrong kind (shown as given) -/
  | bad (shown : String)
  /-- a number >= 0, whole units half up -/
  | num (a : Int)
  | text (s : String)
  | flag (b : Bool)
  deriving Repr, DecidableEq, Inhabited, BEq

/-- The line's `"property"` object; `none` when the key is missing or not an object. -/
def propObj? (j : Json) : Option Json :=
  match j.getObjVal? TaxKernel.K.«property».name with
  | .ok (.obj kvs) => some (.obj kvs)
  | _ => none

/-- A key of an object; `none` when it is missing or `null`. -/
def propVal (o : Json) (k : String) : Option Json :=
  match o.getObjVal? k with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

def readNumVal (v : Json) : PropRead :=
  match v with
  | .num n => if 0 ≤ numToInt n then .num (numToInt n) else .bad v.compress
  | _ => .bad v.compress

def readBoolVal (v : Json) : PropRead :=
  match v with
  | .bool b => .flag b
  | _ => .bad v.compress

def readStrVal (v : Json) : PropRead :=
  match v with
  | .str s => .text s
  | _ => .bad v.compress

def readUseVal (v : Json) : PropRead :=
  match v with
  | .str s => if (PropUse.ofKey? s).isSome then .text s else .bad v.compress
  | _ => .bad v.compress

/-- A `"YYYY-MM-DD"` string: D5 (L057) validated as a real day (before, `parseIsoDate` also took `"2026-02-30"`); D7
2026-12-12: read by `CalDay.ofText?`, so a one-digit month or day (`"2026-7-1"`) is a day again, as in the release,
and an impossible day stays `.bad` (reported by the readers as an unreadable date). -/
def readDateVal (v : Json) : PropRead :=
  match v with
  | .str s => if (CalDay.ofText? s).isSome then .text s else .bad v.compress
  | _ => .bad v.compress

/-- One key of an object, read with `rd`. -/
def readKey (o : Json) (k : String) (rd : Json → PropRead) : PropRead :=
  match propVal o k with
  | some v => rd v
  | none => .absent

/-! Kind-checked reads of a declared key of a record (reviewer D2, L053): the reader follows from the key's declared
kind, so a flag key cannot be read with `readStrVal` nor a text key with `readBoolVal`. Same functions as `readKey`
with the reader named. -/

/-- `readKey o k readBoolVal` on a declared flag key. -/
@[reducible] def _root_.TaxKernel.InputKey.readFlag (k : InputKey) (o : Json) (_h : k.kind ∈ boolKinds := by decide) :
    PropRead := readKey o k.name readBoolVal
/-- `readKey o k readStrVal` on a declared text, date or code key. -/
@[reducible] def _root_.TaxKernel.InputKey.readText (k : InputKey) (o : Json) (_h : k.kind ∈ strKinds := by decide) :
    PropRead := readKey o k.name readStrVal
/-- `readKey o k readNumVal` on a declared number key (a negative number is `.bad`, not 0). -/
@[reducible] def _root_.TaxKernel.InputKey.readNum (k : InputKey) (o : Json) (_h : k.kind ∈ intKinds := by decide) :
    PropRead := readKey o k.name readNumVal
/-- `readKey o k readDateVal` on a declared date key. -/
@[reducible] def _root_.TaxKernel.InputKey.readDate (k : InputKey) (o : Json) (_h : k.kind ∈ strKinds := by decide) :
    PropRead := readKey o k.name readDateVal
/-- `propVal o k` on a declared key (any kind: the raw value, `none` when absent or `null`). -/
@[reducible] def _root_.TaxKernel.InputKey.propVal (k : InputKey) (o : Json) : Option Json := TaxKernel.Global.propVal o k.name

/-- One key of the line's `"property"` object. -/
def readProp (j : Json) (k : String) (rd : Json → PropRead) : PropRead :=
  match propObj? j with
  | none => .absent
  | some o => readKey o k rd

def readPropNum (j : Json) (f : PropNum) : PropRead := readProp j f.key readNumVal
def readPropUse (j : Json) : PropRead := readProp j "use" readUseVal
def readPropZone (j : Json) : PropRead := readProp j "zone" readStrVal
def readPropOwner (j : Json) : PropRead := readProp j "ownerOccupied" readBoolVal
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem readProp_noProperty (j : Json) (h : propObj? j = none) (k : String) (rd : Json → PropRead) :
    readProp j k rd = .absent := by
  simp [readProp, h]

/-- What a line says about the transfers. -/
inductive TransfersRead where
  | absent
  | bad (shown : String)
  | list (ts : List Json)
  deriving Inhabited

def readTransfers (j : Json) : TransfersRead :=
  match propObj? j with
  | none => .absent
  | some o =>
    match propVal o TaxKernel.K.«transfers».name with
    | none => .absent
    | some (.arr a) => .list a.toList
    | some v => .bad v.compress
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem readTransfers_noProperty (j : Json) (h : propObj? j = none) : readTransfers j = .absent := by
  simp [readTransfers, h]

/-- `"property"."<k>"` -/
def propPath (k : String) : String := "\"property\".\"" ++ k ++ "\""

/-- `"property"."transfers"[i]."<k>"` (i from 1) -/
def transferPath (i : Nat) (k : String) : String := "\"property\".\"transfers\"[" ++ toString i ++ "].\"" ++ k ++ "\""

def absentWhy (path : String) : String := "input absent (" ++ path ++ ")"
def badWhy (path shown : String) : String := "input unreadable (" ++ path ++ ": " ++ shown ++ ")"

/-! ## Conditions -/

/-- How a condition, or a list of them, stands. -/
inductive CondRes where
  | holds
  | fails
  /-- an input it needs is absent or unreadable (or the case is not computed): the reason -/
  | unknown (why : String)
  deriving Repr, DecidableEq, Inhabited, BEq

/-- A read fact against a test: absent or unreadable is unknown. -/
def CondRes.ofRead (path : String) (r : PropRead) (test : PropRead → Bool) : CondRes :=
  match r with
  | .absent => .unknown (absentWhy path)
  | .bad v => .unknown (badWhy path v)
  | r => if test r then .holds else .fails

/-- Any failure fails (the levy does not apply); else the first unknown; else it holds. -/
def CondRes.all (rs : List CondRes) : CondRes :=
  if rs.any (· == .fails) then .fails
  else match rs.find? (· != .holds) with
    | some r => r
    | none => .holds
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem CondRes.all_nil : CondRes.all [] = .holds := rfl

/-- A condition on the property. -/
inductive PropCond where
  /-- `"use"` is one of these -/
  | use (us : List PropUse)
  /-- `"zone"` is one of these -/
  | zone (zs : List String)
  /-- `"ownerOccupied"` is this -/
  | ownerOccupied (b : Bool)
  /-- the fact is at most this -/
  | atMost (f : PropNum) (x : Int)
  /-- the fact is above this -/
  | above (f : PropNum) (x : Int)
  deriving Repr, Inhabited

/-- The zone, or the model's declared zone when the line gives none. -/
def zoneRead (j : Json) (dz : Option String) : PropRead :=
  match readPropZone j, dz with
  | .absent, some z => .text z
  | r, _ => r

def PropCond.eval (j : Json) (dz : Option String) : PropCond → CondRes
  | .use us => CondRes.ofRead (propPath "use") (readPropUse j) fun r =>
      match r with
      | .text s => us.any (·.key == s)
      | _ => false
  | .zone zs => CondRes.ofRead (propPath "zone") (zoneRead j dz) fun r =>
      match r with
      | .text s => zs.contains s
      | _ => false
  | .ownerOccupied b => CondRes.ofRead (propPath "ownerOccupied") (readPropOwner j) fun r =>
      match r with
      | .flag x => x == b
      | _ => false
  | .atMost f x => CondRes.ofRead (propPath f.key) (readPropNum j f) fun r =>
      match r with
      | .num a => decide (a ≤ x)
      | _ => false
  | .above f x => CondRes.ofRead (propPath f.key) (readPropNum j f) fun r =>
      match r with
      | .num a => decide (x < a)
      | _ => false

def PropCond.usesZone : PropCond → Bool
  | .zone _ => true
  | _ => false

/-! ## Rate tables -/

/-- One band of a rate table: up to `upTo` of the base (−1: no limit) the rate `rateNum / rateDen` (the table's
`rateDen`); in a whole-base table, also the fixed amount `fixed` for a base in this band. -/
structure PropBand where
  upTo : Int := -1
  rateNum : Int := 0
  fixed : Int := 0
  deriving Repr, Inhabited, BEq

/-- Σ over ascending bands of (the part of `b` in the band) × `rateNum`. -/
def marginalTicks (bands : List PropBand) (b : Int) : Int :=
  go bands 0
where
  go : List PropBand → Int → Int
    | [], _ => 0
    | x :: rest, lo =>
      if x.upTo < 0 then pos (b - lo) * x.rateNum
      else pos (min b x.upTo - lo) * x.rateNum + go rest x.upTo

/-- A rate table on a base: marginal bands (default) or whole-base bands (`whole`: the band the whole base falls in
applies, its `fixed` plus its rate on the whole base, or with `excess` on the part above the band's lower limit, the
previous band's `upTo`: "cuota fija + tasa sobre el excedente"; a base above every limit takes the last band); due
rounded down, at least `minimum`. -/
structure PropRate where
  bands : List PropBand := []
  rateDen : Int := 1
  whole : Bool := false
  excess : Bool := false
  minimum : Int := 0
  deriving Repr, Inhabited

/-- The band a whole base falls in, with its lower limit (the previous band's `upTo`, 0 for the first). -/
def wholeBandLo (bands : List PropBand) (b : Int) : PropBand × Int :=
  go bands 0
where
  go : List PropBand → Int → PropBand × Int
    | [], lo => (default, lo)
    | [x], lo => (x, lo)
    | x :: rest, lo => if x.upTo < 0 || decide (b ≤ x.upTo) then (x, lo) else go rest x.upTo

def PropRate.wholeBand (r : PropRate) (b : Int) : PropBand := (wholeBandLo r.bands b).1

def PropRate.due (r : PropRate) (b : Int) : Int :=
  let d := if r.whole then
      let (x, lo) := wholeBandLo r.bands b
      x.fixed + divR .down ((if r.excess then pos (b - lo) else b) * x.rateNum) r.rateDen
    else divR .down (marginalTicks r.bands b) r.rateDen
  max r.minimum d

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- One open band, no minimum: the base × the rate, rounded down. -/
theorem PropRate.due_flat (rn den b : Int) (hb : 0 ≤ b) (hr : 0 ≤ rn) (hd : 0 < den) :
    ({ bands := [{ rateNum := rn }], rateDen := den } : PropRate).due b = divR .down (b * rn) den := by
  have hn : 0 ≤ b * rn := Int.mul_nonneg hb hr
  have hq : 0 ≤ b * rn / den := Int.ediv_nonneg hn (Int.le_of_lt hd)
  have hb' : max 0 b = b := Int.max_eq_right hb
  simp [PropRate.due, marginalTicks, marginalTicks.go, divR, pos, hb']
  omega

/-- The base after a ratio and an exempt amount (never below 0). -/
def relieveProp (num den ex b : Int) : Int := pos (divR .down (pos b * num) den - ex)

/-- The outcome for one levy (and one transfer). -/
inductive PropStatus where
  /-- the levy does not apply -/
  | skip
  /-- it may apply but is not computed: the reason -/
  | note (why : String)
  /-- computed on this base -/
  | go (a : Int)
  deriving Repr, DecidableEq, Inhabited, BEq

/-! ## Recurrent levies (4100) -/

/-- A recurrent tax on the property. -/
structure PropertyLevy where
  oecd : Oecd := .propertyRecurrent
  /-- the statute's name of the tax -/
  tax : String
  /-- the fact taxed -/
  base : PropNum := .marketValue
  /-- the share of the fact taxed, `ratioNum / ratioDen`, then less `exempt` -/
  ratioNum : Int := 1
  ratioDen : Int := 1
  exempt : Int := 0
  rate : PropRate := {}
  /-- every condition must hold -/
  conds : List PropCond := []
  /-- the zone taken when the line gives none (the model's reference municipality), said in the statute -/
  defaultZone : Option String := none
  /-- a case the model does not price: never charged, listed with this reason when it applies -/
  unpriced : Option String := none
  entity : Option EntityKind := none
  level : Level := .local
  bearer : Bearer := .entity
  statute : String := ""
  /-- L057 (reviewer D14): the typed id its charges carry (`Charge.isId`), for a later rule that selects them; not printed -/
  chargeId : Option ChargeId := none
  deriving Inhabited

namespace PropertyLevy

def forEntity (l : PropertyLevy) (g : CanonGlobal) : Bool :=
  match l.entity with
  | none => true
  | some k => g.entity == k

def condsRes (l : PropertyLevy) (g : CanonGlobal) : CondRes :=
  CondRes.all (l.conds.map (·.eval g.raw l.defaultZone))

def status (l : PropertyLevy) (g : CanonGlobal) : PropStatus :=
  if l.forEntity g then
    match l.condsRes g with
    | .fails => .skip
    | .unknown why => .note why
    | .holds =>
      match l.unpriced with
      | some why => .note why
      | none =>
        match readPropNum g.raw l.base with
        | .num a => .go a
        | .bad v => .note (badWhy (propPath l.base.key) v)
        | _ => .note (absentWhy (propPath l.base.key))
  else .skip

def relieved (l : PropertyLevy) (a : Int) : Int := relieveProp l.ratioNum l.ratioDen l.exempt a

/-- `"; zone not given: taken as <z>"` when the declared zone was used. -/
def zoneNote (l : PropertyLevy) (g : CanonGlobal) : String :=
  match readPropZone g.raw, l.defaultZone with
  | .absent, some z => if l.conds.any (·.usesZone) then s!"; \"property\".\"zone\" not given: taken as {z}" else ""
  | _, _ => ""

def charges (l : PropertyLevy) (g : CanonGlobal) : List Charge :=
  match l.status g with
  | .go a => [charge l.oecd l.tax a l.relieved l.rate.due (event := "property") (level := l.level)
      (bearer := l.bearer) (statute := l.statute ++ l.zoneNote g) (chargeId := l.chargeId)]
  | _ => []

/-- The `unsupported` line of a levy that may apply but is not computed. -/
def note? (l : PropertyLevy) (g : CanonGlobal) : Option String :=
  match l.status g with
  | .note why => some (l.oecd.code ++ " " ++ l.tax ++ ": not computed: " ++ why)
  | _ => none
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem status_noProperty (l : PropertyLevy) (g : CanonGlobal) (h : propObj? g.raw = none) (a : Int) :
    l.status g ≠ .go a := by
  have hr : readPropNum g.raw l.base = .absent := readProp_noProperty g.raw h _ _
  unfold status
  split
  · split
    · simp
    · simp
    · split
      · simp
      · rw [hr]; simp
  · simp

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **No `"property"`: no charge.** -/
theorem charges_noProperty (l : PropertyLevy) (g : CanonGlobal) (h : propObj? g.raw = none) : l.charges g = [] := by
  unfold charges
  split
  · rename_i a ha
    exact absurd ha (status_noProperty l g h a)
  · rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem charges_length_le (l : PropertyLevy) (g : CanonGlobal) : (l.charges g).length ≤ 1 := by
  unfold charges
  split <;> simp

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A computed levy: exactly one charge, its due the table on the relieved base. -/
theorem charges_go (l : PropertyLevy) (g : CanonGlobal) (a : Int) (h : l.status g = .go a) :
    (l.charges g).map (·.due) = [l.rate.due (l.relieved a)] := by
  simp [charges, h, charge, appliedCredit, pos]
  generalize l.rate.due (l.relieved a) = q
  omega

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **No `"property"`: an unconditional, priced levy is listed as not computed, naming its fact.** -/
theorem note_noProperty (l : PropertyLevy) (g : CanonGlobal) (h : propObj? g.raw = none) (he : l.forEntity g = true)
    (hc : l.conds = []) (hu : l.unpriced = none) :
    l.note? g = some (l.oecd.code ++ " " ++ l.tax ++ ": not computed: " ++ absentWhy (propPath l.base.key)) := by
  have hr : readPropNum g.raw l.base = .absent := readProp_noProperty g.raw h _ _
  simp [note?, status, he, condsRes, hc, CondRes.all_nil, hu, hr]

end PropertyLevy

/-! ## Transfer levies (4400) -/

/-- What a transfer levy is charged on. -/
inductive TransferBase where
  /-- the transfer's `"price"` -/
  | price
  /-- a fact of the property -/
  | fact (f : PropNum)
  /-- the highest of the price and these facts (each must be given) -/
  | priceOr (fs : List PropNum)
  deriving Repr, Inhabited

/-- A condition on a transfer. -/
inductive TransferCond where
  | prop (c : PropCond)
  | firstHome (b : Bool)
  | newBuild (b : Bool)
  /-- `"buyerType"` is one of these -/
  | buyerType (ts : List String)
  | priceAtMost (x : Int)
  | priceAbove (x : Int)
  deriving Repr, Inhabited

/-- Who bears a transfer levy: the entity as buyer (a transfer without `"role"`, or `"role": "buyer"`) or as seller. -/
inductive TransferSide where
  | buyer | seller
  deriving Repr, DecidableEq, Inhabited, BEq

def TransferCond.eval (j t : Json) (i : Nat) (dz : Option String) : TransferCond → CondRes
  | .prop c => c.eval j dz
  | .firstHome b => CondRes.ofRead (transferPath i "firstHome") (readKey t TaxKernel.K.«firstHome».name readBoolVal) fun r =>
      match r with
      | .flag x => x == b
      | _ => false
  | .newBuild b => CondRes.ofRead (transferPath i "newBuild") (readKey t TaxKernel.K.«newBuild».name readBoolVal) fun r =>
      match r with
      | .flag x => x == b
      | _ => false
  | .buyerType ts => CondRes.ofRead (transferPath i "buyerType") (readKey t TaxKernel.K.«buyerType».name readStrVal) fun r =>
      match r with
      | .text s => ts.contains s
      | _ => false
  | .priceAtMost x => CondRes.ofRead (transferPath i "price") (readKey t TaxKernel.K.«price».name readNumVal) fun r =>
      match r with
      | .num a => decide (a ≤ x)
      | _ => false
  | .priceAbove x => CondRes.ofRead (transferPath i "price") (readKey t TaxKernel.K.«price».name readNumVal) fun r =>
      match r with
      | .num a => decide (x < a)
      | _ => false

def TransferCond.propOnly : TransferCond → Option PropCond
  | .prop c => some c
  | _ => none

/-- A tax on each transfer of the property. -/
structure TransferLevy where
  oecd : Oecd := .transactions
  tax : String
  base : TransferBase := .price
  ratioNum : Int := 1
  ratioDen : Int := 1
  exempt : Int := 0
  rate : PropRate := {}
  conds : List TransferCond := []
  defaultZone : Option String := none
  side : TransferSide := .buyer
  /-- the levy applies to transfers dated `validFrom <= date < validTo` (`none`: open); an undated transfer is
  computed only when the window holds the whole year. L058 (reviewer D4 2026-12-12): typed calendar days checked when the
  table is built (were `"YYYY-MM-DD"` Strings, `""` open, where a malformed date silently read as open) -/
  validFrom : Option CalDay := none
  validTo : Option CalDay := none
  unpriced : Option String := none
  entity : Option EntityKind := none
  level : Level := .central
  bearer : Bearer := .entity
  statute : String := ""
  /-- L057 (reviewer D14): the typed id its charges carry (`Charge.isId`), for a later rule that selects them; not printed -/
  chargeId : Option ChargeId := none
  deriving Inhabited

namespace TransferLevy

def forEntity (l : TransferLevy) (g : CanonGlobal) : Bool :=
  match l.entity with
  | none => true
  | some k => g.entity == k

def head (l : TransferLevy) : String := l.oecd.code ++ " " ++ l.tax

def openWindow (l : TransferLevy) : Bool := l.validFrom.isNone && l.validTo.isNone

/-- Days of `year` inside the window. -/
def windowDays (l : TransferLevy) (year : Nat) : Nat := endDayOf year l.validTo - startDayOf year l.validFrom

/-- The transfer's role holds the levy's side (`"role"` absent: the buyer). -/
def roleRes (l : TransferLevy) (t : Json) (i : Nat) : CondRes :=
  match readKey t TaxKernel.K.«role».name readStrVal with
  | .absent => if l.side == .buyer then .holds else .fails
  | .text "buyer" => if l.side == .buyer then .holds else .fails
  | .text "seller" => if l.side == .seller then .holds else .fails
  | .text s => .unknown (badWhy (transferPath i "role") ("\"" ++ s ++ "\""))
  | .bad v => .unknown (badWhy (transferPath i "role") v)
  | _ => .fails

/-- The transfer's date: its `"date"`, else the line's `"date"`; `none` when neither gives one. -/
def transferDate (j t : Json) : Option String :=
  match readKey t TaxKernel.K.«date».name readDateVal with
  | .text s => some s
  | _ =>
    let d := TaxKernel.K.«date».str j
    if (parseIsoDate d).isSome then some d else none

/-- The date against the year and the window: a date of another year is not computed here (listed); a dated
transfer outside the window does not take the levy; an undated one is computed only when the window holds the whole
year (none of it: no levy; part of it: listed). -/
def dateRes (l : TransferLevy) (g : CanonGlobal) (t : Json) (i : Nat) : CondRes :=
  match readKey t TaxKernel.K.«date».name readDateVal with
  | .bad v => .unknown (badWhy (transferPath i "date") v)
  | _ =>
    match transferDate g.raw t with
    | some d =>
      match parseIsoDate d with
      | some (y, day) =>
        if y != g.year then .unknown s!"transfer {i} dated {d} is outside {g.year}"
        else if l.openWindow || (decide (startDayOf g.year l.validFrom ≤ day) && decide (day < endDayOf g.year l.validTo))
          then .holds else .fails
      | none => .fails
    | none =>
      if l.openWindow || l.windowDays g.year == daysInYear g.year then .holds
      else if l.windowDays g.year == 0 then .fails
      else .unknown (absentWhy (transferPath i "date"))

def baseRead (l : TransferLevy) (j t : Json) (i : Nat) : Except String Int :=
  let price : Except String Int :=
    match readKey t TaxKernel.K.«price».name readNumVal with
    | .num a => .ok a
    | .bad v => .error (badWhy (transferPath i "price") v)
    | _ => .error (absentWhy (transferPath i "price"))
  let fact (f : PropNum) : Except String Int :=
    match readPropNum j f with
    | .num a => .ok a
    | .bad v => .error (badWhy (propPath f.key) v)
    | _ => .error (absentWhy (propPath f.key))
  match l.base with
  | .price => price
  | .fact f => fact f
  | .priceOr fs => fs.foldl (fun acc f => match acc, fact f with
      | .ok a, .ok b => .ok (max a b)
      | .error e, _ => .error e
      | _, .error e => .error e) price

def condsRes (l : TransferLevy) (g : CanonGlobal) (t : Json) (i : Nat) : CondRes :=
  CondRes.all (l.conds.map (·.eval g.raw t i l.defaultZone))

/-- One transfer: role, conditions (a failing one: the levy does not apply), year, other conditions, window, then the
base. -/
def statusAt (l : TransferLevy) (g : CanonGlobal) (t : Json) (i : Nat) : PropStatus :=
  if l.forEntity g then
    match l.roleRes t i with
    | .fails => .skip
    | .unknown why => .note why
    | .holds =>
      let c := l.condsRes g t i
      if c == .fails then .skip else
      match l.dateRes g t i with
      | .fails => .skip
      | .unknown why => .note why
      | .holds =>
        match c with
        | .unknown why => .note why
        | _ =>
          match l.unpriced with
          | some why => .note why
          | none =>
            match l.baseRead g.raw t i with
            | .ok a => .go a
            | .error why => .note why
  else .skip

def relieved (l : TransferLevy) (a : Int) : Int := relieveProp l.ratioNum l.ratioDen l.exempt a

def zoneNote (l : TransferLevy) (g : CanonGlobal) : String :=
  match readPropZone g.raw, l.defaultZone with
  | .absent, some z =>
    if l.conds.any (fun c => match c with | .prop pc => pc.usesZone | _ => false)
    then s!"; \"property\".\"zone\" not given: taken as {z}" else ""
  | _, _ => ""

def chargeAt (l : TransferLevy) (g : CanonGlobal) (t : Json) (i : Nat) : Option Charge :=
  match l.statusAt g t i with
  | .go a => some { charge l.oecd l.tax a l.relieved l.rate.due (event := s!"property transfer {i}") (level := l.level)
      (bearer := l.bearer) (statute := l.statute ++ l.zoneNote g) (chargeId := l.chargeId) with transfer := some i }  -- L057 (reviewer D10): typed transfer
  | _ => none

def charges (l : TransferLevy) (g : CanonGlobal) : List Charge :=
  match readTransfers g.raw with
  | .list ts => ts.zipIdx.filterMap fun (t, k) => l.chargeAt g t (k + 1)
  | _ => []

/-- The property conditions alone (for a line that gives no transfers). -/
def propRes (l : TransferLevy) (g : CanonGlobal) : CondRes :=
  CondRes.all ((l.conds.filterMap (·.propOnly)).map (·.eval g.raw l.defaultZone))

/-- The `unsupported` lines: transfers absent or unreadable (when the levy may apply in the year), and each transfer
the levy may apply to but does not compute. -/
def notes (l : TransferLevy) (g : CanonGlobal) : List String :=
  if l.forEntity g then
    match readTransfers g.raw with
    | .list ts => ts.zipIdx.filterMap fun (t, k) =>
        match l.statusAt g t (k + 1) with
        | .note why => some (l.head ++ ": not computed: " ++ why)
        | _ => none
    | .absent =>
      if l.propRes g != .fails && 0 < l.windowDays g.year
      then [l.head ++ ": not computed: " ++ absentWhy "\"property\".\"transfers\""] else []
    | .bad v =>
      if l.propRes g != .fails && 0 < l.windowDays g.year
      then [l.head ++ ": not computed: " ++ badWhy "\"property\".\"transfers\"" v] else []
  else []

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **No transfers given: no charge.** -/
theorem charges_noTransfers (l : TransferLevy) (g : CanonGlobal) (h : readTransfers g.raw = .absent) :
    l.charges g = [] := by
  simp [charges, h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem charges_noProperty (l : TransferLevy) (g : CanonGlobal) (h : propObj? g.raw = none) : l.charges g = [] :=
  charges_noTransfers l g (readTransfers_noProperty g.raw h)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **No `"property"`: a levy without property conditions that may apply in the year is listed, naming the
transfers.** -/
theorem notes_noProperty (l : TransferLevy) (g : CanonGlobal) (h : propObj? g.raw = none) (he : l.forEntity g = true)
    (hc : l.conds = []) (hw : 0 < l.windowDays g.year) :
    l.notes g = [l.head ++ ": not computed: " ++ absentWhy "\"property\".\"transfers\""] := by
  have ht := readTransfers_noProperty g.raw h
  simp [notes, he, ht, propRes, hc, CondRes.all_nil, hw] <;> decide

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- At most one charge per transfer. -/
theorem charges_length_le (l : TransferLevy) (g : CanonGlobal) (ts : List Json) (h : readTransfers g.raw = .list ts) :
    (l.charges g).length ≤ ts.length := by
  simp only [charges, h]
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

end TransferLevy

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D14 2026-12-12): every charge of a property levy carries the levy's typed id (and its tax name). -/
theorem PropertyLevy.charges_chargeId (l : PropertyLevy) (g : CanonGlobal) :
    ∀ c ∈ l.charges g, c.chargeId = l.chargeId ∧ c.tax = l.tax := by
  intro c hc; unfold PropertyLevy.charges at hc; split at hc <;> simp_all [charge]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D14): a transfer levy's charge carries the levy's typed id (and its tax name). -/
theorem TransferLevy.chargeAt_chargeId (l : TransferLevy) (g : CanonGlobal) (t : Json) (i : Nat) (c : Charge)
    (h : l.chargeAt g t i = some c) : c.chargeId = l.chargeId ∧ c.tax = l.tax := by
  unfold TransferLevy.chargeAt at h; split at h <;> simp_all [charge] <;> (subst h; exact ⟨rfl, rfl⟩)

/-! ## Families -/

/-- Every levy's charges. -/
def propertyLevyCharges (ls : List PropertyLevy) (ts : List TransferLevy) (g : CanonGlobal) : List Charge :=
  ls.flatMap (·.charges g) ++ ts.flatMap (·.charges g)

/-- One family for the property levies of a model (covers their headings). -/
def propertyLevyFamily (name : String) (ls : List PropertyLevy) (ts : List TransferLevy := []) : Family :=
  { name, covers := (ls.map (·.oecd) ++ ts.map (·.oecd)).eraseDups, run := fun _ g _ => propertyLevyCharges ls ts g }

/-- The `unsupported` lines of the levies that may apply but are not computed. -/
def propertyLevyNotes (ls : List PropertyLevy) (ts : List TransferLevy := []) (g : CanonGlobal) : List String :=
  (ls.filterMap (·.note? g) ++ ts.flatMap (·.notes g)).eraseDups
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem propFlatMap_nil_of {α β : Type} (ls : List α) (f : α → List β) (h : ∀ x ∈ ls, f x = []) : ls.flatMap f = [] := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A line without `"property"` books no property charge**, whatever the levies. -/
theorem propertyLevyFamily_noProperty (name : String) (ls : List PropertyLevy) (ts : List TransferLevy) (g : CanonGlobal)
    (args : List String) (prior : List Charge) (h : propObj? g.raw = none) :
    (propertyLevyFamily name ls ts).run args g prior = [] := by
  show propertyLevyCharges ls ts g = []
  unfold propertyLevyCharges
  rw [propFlatMap_nil_of ls _ (fun l _ => l.charges_noProperty g h),
      propFlatMap_nil_of ts _ (fun l _ => l.charges_noProperty g h)]
  rfl

def kernelVersionProperty : String := "TaxKernel 2.15.0 (2026-11-23)"

end TaxKernel.Global
