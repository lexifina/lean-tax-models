import TaxKernel.Global
import TaxKernel.Global2.Basket
import TaxKernel.Global2.Lease
import TaxKernel.Global2.Sector
import TaxKernel.Global2.Flows
import TaxKernel.Global2.Property
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# TaxKernel.Global2.Attributes (2.17.0, 2026-11-23): small attribute inputs, optional and absent by default

Taxes whose rate or scope depends on a simple attribute the canon did not read (who owns a farm and how many farms,
whether a dwelling is a house or a flat, who pays an interest or a dividend, when a share was bought, whether a basket
good is imported, a company's balance-sheet total, the foreign-currency part of bank flows, a worker's nationality).
Every one is **optional**; nothing existing reads it, so a line without it (every line before 2.17.0) gives the 2.16.0
output byte for byte in every model, every year.

| input | keys |
|---|---|
| `"property"` (2.15.0) + | `ownerNational` (`true`/`false`), `ownerNationality` (ISO code, compared with the levy's `country`), `farms` (farms of the owner, this one included, >= 1), `dwelling` (`"house"` or `"flat"`) |
| `"incomes"[i]` (2.0) + | `payer` (`bank`, `company`, `government`, `fund`, `individual`, `other`), `payerResident` (`true`/`false`), `date` |
| `"incomePayers"` (object) | `"interest"` / `"dividends"`: `{payer, payerResident}` of the 1.x household's aggregate interest and dividends |
| `"disposals"[i]` (2.0) + | `acquired` (`"YYYY-MM-DD"`, the acquisition date), `date` (the sale date; else the line's `"date"`) |
| `"consumption"[i]` (2.0) | `imported` (2.1.0) read three-valued: `true` / `false` given; else the good in the top-level `"importedGoods"` (imported) or `"localGoods"` (local); else absent |
| `"company"` (2.0) | `assets` (the balance-sheet total) read three-valued: a company line without the key is listed, not charged 0 |
| `"flows"` (2.14.0) + | `foreignCurrencyBp` (0 ... 10000: the part of every flow amount made in foreign currency, basis points) |
| `household.adults[i]` (2.9.0) | `national`, `nationality`, `resident`: unchanged, now also read by wage levies |

A key that is missing or `null` is **absent**; a value of the wrong kind is **unreadable** (`PropRead`); either books
**no charge** and the levy's notes list it ("not computed: input absent (...)"). A given value, 0 included, is computed.
-/

namespace TaxKernel.Global
open Lean

/-! ## Reading -/

/-- A string from `allowed` (`[]`: any non-empty string). -/
def readTextIn (allowed : List String) (v : Json) : PropRead :=
  match v with
  | .str s => if s.isEmpty then .bad v.compress else if allowed.isEmpty || allowed.contains s then .text s else .bad v.compress
  | _ => .bad v.compress

/-- A whole number of basis points, 0 ... 10000. -/
def readBpVal (v : Json) : PropRead :=
  match readNumVal v with
  | .num a => if a ≤ 10000 then .num a else .bad v.compress
  | r => r

/-- A count >= 1. -/
def readCountVal (v : Json) : PropRead :=
  match readNumVal v with
  | .num a => if 1 ≤ a then .num a else .bad v.compress
  | r => r

/-- Key `k` of the line's object `obj` (absent when the object or the key is missing or `null`). -/
def readIn (j : Json) (obj k : String) (rd : Json → PropRead) : PropRead :=
  match j.getObjVal? obj with
  | .ok o@(.obj _) => readKey o k rd
  | _ => .absent
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem readKey_null (k : String) (rd : Json → PropRead) : readKey Json.null k rd = .absent := by
  rfl

/-- The line's top-level `"date"` (`""`: undated). -/
def attrLineDate (g : CanonGlobal) : String := TaxKernel.K.«date».str g.raw

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A list whose every element maps to `[]` flat-maps to `[]`. -/
theorem attrFlatMap_nil_of {α β : Type} (ls : List α) (f : α → List β) (h : ∀ a, f a = []) : ls.flatMap f = [] := by
  induction ls with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons, h a, ih]; rfl

/-! ## Date windows (the `FlowLevy` rule: a dated item pays when its date is in the window, an undated one the
window's days of the year) -/

structure AttrWindow where
  validFrom : Option CalDay := none
  validTo : Option CalDay := none
  deriving Repr, Inhabited, BEq

namespace AttrWindow

def isOpen (w : AttrWindow) : Bool := w.validFrom.isNone && w.validTo.isNone

def days (w : AttrWindow) (year : Nat) : Nat := endDayOf year w.validTo - startDayOf year w.validFrom

def applies (w : AttrWindow) (year : Nat) (date : String) : Bool :=
  w.isOpen ||
    match dayOfYear? year date with
    | some d => decide (startDayOf year w.validFrom ≤ d) && decide (d < endDayOf year w.validTo)
    | none => decide (0 < w.days year)

def share (w : AttrWindow) (year : Nat) (date : String) (a : Int) : Int :=
  if w.isOpen || (dayOfYear? year date).isSome then a else scaleDays a (w.days year) (daysInYear year)

def shareNote (w : AttrWindow) (year : Nat) (date : String) : String :=
  if w.isOpen || (dayOfYear? year date).isSome || w.days year == daysInYear year then "" else
    s!"; {w.days year}/{daysInYear year} of the year's amount"

/-- The whole year is inside the window. -/
def wholeYear (w : AttrWindow) (year : Nat) : Bool := w.isOpen || w.days year == daysInYear year
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem share_open (w : AttrWindow) (y : Nat) (d : String) (a : Int) (h : w.isOpen = true) : w.share y d a = a := by
  simp [share, h]

end AttrWindow

/-! ## Property attributes: the owner's nationality, the number of farms, the dwelling type -/

def dwellingKinds : List String := ["house", "flat"]

def readDwelling (j : Json) : PropRead := readProp j "dwelling" (readTextIn dwellingKinds)
def readFarms (j : Json) : PropRead := readProp j "farms" readCountVal

/-- The owner is a national of `country`: `"property"."ownerNational"`; else `"property"."ownerNationality"` compared
with `country`; else (a household line) its first adult's `"national"` (or `"nationality"` compared with `country`). -/
def readOwnerNational (g : CanonGlobal) (country : CountryIn) : PropRead :=
  match readProp g.raw "ownerNational" readBoolVal with
  | .absent =>
    match readProp g.raw "ownerNationality" (readTextIn []) with
    -- L057 (reviewer D6 2026-12-12): the given text is read as an ISO 3166 code; text that is not one is reported as a bad value
    | .text s => match country, CountryIn.ofString ((squash s).toUpper) with
      | .absent, _ => .absent
      | .code c, .code o => .flag (c == o)
      | _, .absent => .absent
      | _, _ => .bad s
    | .bad v => .bad v
    | _ =>
      if g.entity == .household then
        let f := adultNationality g 0
        match (if country == .absent then f.national else f.national? country) with
        | some b => .flag b
        | none => .absent
      else .absent
  | r => r

inductive PropAttrCond where
  /-- the owner is (`true`) or is not (`false`) a national -/
  | ownerNational (b : Bool)
  /-- `"property"."dwelling"` is one of these -/
  | dwelling (kinds : List String)
  | farmsAtMost (n : Int)
  | farmsAbove (n : Int)
  deriving Repr, Inhabited

def PropAttrCond.eval (g : CanonGlobal) (country : CountryIn) : PropAttrCond → CondRes
  | .ownerNational b => CondRes.ofRead (propPath "ownerNational") (readOwnerNational g country) (· == .flag b)
  | .dwelling ks => CondRes.ofRead (propPath "dwelling") (readDwelling g.raw) fun r =>
      match r with | .text s => ks.contains s | _ => false
  | .farmsAtMost n => CondRes.ofRead (propPath "farms") (readFarms g.raw) fun r =>
      match r with | .num a => decide (a ≤ n) | _ => false
  | .farmsAbove n => CondRes.ofRead (propPath "farms") (readFarms g.raw) fun r =>
      match r with | .num a => decide (n < a) | _ => false

/-- A `PropertyLevy` (2.15.0) that applies only when its attribute conditions hold; `farmStepNum` adds that much to
every band's `rateNum` for each farm above the first (it then needs `"farms"`). -/
structure PropAttrLevy where
  levy : PropertyLevy
  when : List PropAttrCond := []
  /-- ISO 3166 code of the model's country (for `ownerNationality` / `nationality`; L057 (reviewer D6 2026-12-12): was a String) -/
  country : CountryIn := .absent
  farmStepNum : Int := 0
  deriving Inhabited

namespace PropAttrLevy

def whenRes (l : PropAttrLevy) (g : CanonGlobal) : CondRes :=
  CondRes.all (l.when.map (·.eval g l.country) ++
    (if l.farmStepNum == 0 then [] else [PropAttrCond.eval g l.country (.farmsAbove 0)]))

def farmsOf (g : CanonGlobal) : Int := match readFarms g.raw with | .num a => a | _ => 1

def effective (l : PropAttrLevy) (g : CanonGlobal) : PropertyLevy :=
  if l.farmStepNum == 0 then l.levy else
    let k := farmsOf g - 1
    { l.levy with
      rate := { l.levy.rate with bands := l.levy.rate.bands.map fun b => { b with rateNum := b.rateNum + l.farmStepNum * k } },
      statute := l.levy.statute ++ s!"; farm {farmsOf g} of the owner: {k} step(s) of {l.farmStepNum}/{l.levy.rate.rateDen}" }

def charges (l : PropAttrLevy) (g : CanonGlobal) : List Charge :=
  match l.whenRes g with
  | .holds => (l.effective g).charges g
  | _ => []

def head (l : PropAttrLevy) : String := l.levy.oecd.code ++ " " ++ l.levy.tax

def note? (l : PropAttrLevy) (g : CanonGlobal) : Option String :=
  match l.whenRes g with
  | .fails => none
  | .holds => (l.effective g).note? g
  | .unknown why =>
    match l.levy.status g with
    | .skip => none
    | .note w => some (l.head ++ ": not computed: " ++ w)
    | .go _ => some (l.head ++ ": not computed: " ++ why)
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem charges_noProperty (l : PropAttrLevy) (g : CanonGlobal) (h : propObj? g.raw = none) : l.charges g = [] := by
  unfold charges; split
  · exact PropertyLevy.charges_noProperty _ _ h
  · rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem charges_unknown (l : PropAttrLevy) (g : CanonGlobal) (w : String) (h : l.whenRes g = .unknown w) :
    l.charges g = [] := by
  simp [charges, h]

end PropAttrLevy

def propAttrFamily (name : String) (ls : List PropAttrLevy) : Family :=
  { name, covers := (ls.map (·.levy.oecd)).eraseDups, run := fun _ g _ => ls.flatMap (·.charges g) }

def propAttrNotes (ls : List PropAttrLevy) (g : CanonGlobal) : List String := (ls.filterMap (·.note? g)).eraseDups
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem propAttrFamily_noProperty (name : String) (ls : List PropAttrLevy) (g : CanonGlobal) (args : List String)
    (prior : List Charge) (h : propObj? g.raw = none) : (propAttrFamily name ls).run args g prior = [] :=
  attrFlatMap_nil_of ls _ fun l => PropAttrLevy.charges_noProperty l g h

/-! ## Workers: the adult's nationality and residence (2.9.0 fields) on wage levies -/

inductive AdultCond where
  /-- a national (`"national"`, else `"nationality"` compared with the levy's `country`) -/
  | national (b : Bool)
  | resident (b : Bool)
  deriving Repr, Inhabited

def adultPath (i : Nat) (k : String) : String := "\"household\".\"adults\"[" ++ toString i ++ "].\"" ++ k ++ "\""

def AdultCond.eval (g : CanonGlobal) (country : CountryIn) (i : Nat) : AdultCond → CondRes
  | .national b =>
    let f := adultNationality g i
    match (if country == .absent then f.national else f.national? country) with
    | some x => if x == b then .holds else .fails
    | none => .unknown (absentWhy (adultPath i "national"))
  | .resident b =>
    match (adultNationality g i).resident with
    | some x => if x == b then .holds else .fails
    | none => .unknown (absentWhy (adultPath i "resident"))

inductive WageField where
  | wages | selfEmployment
  deriving Repr, Inhabited, BEq

/-- A contribution or levy on each adult's wages (or self-employment income) whose scope depends on the adult's
nationality or residence. Household lines only; one charge per adult. -/
structure WageAttrLevy where
  oecd : Oecd := .sscEmployee
  tax : String
  field : WageField := .wages
  conds : List AdultCond := []
  /-- ISO 3166 code of the model's country (L057, reviewer D6 2026-12-12: was a String) -/
  country : CountryIn := .absent
  rateNum : Int
  rateDen : Int := 100
  /-- the annual base of one adult is at most this (−1: no ceiling) -/
  cap : Int := -1
  validFrom : Option CalDay := none
  validTo : Option CalDay := none
  unpriced : Option String := none
  level : Level := .social
  bearer : Bearer := .entity
  statute : String := ""
  deriving Inhabited

namespace WageAttrLevy

def window (l : WageAttrLevy) : AttrWindow := { validFrom := l.validFrom, validTo := l.validTo }

def amountOf (l : WageAttrLevy) (a : Adult) : Int :=
  match l.field with | .wages => a.wages | .selfEmployment => a.selfEmployment

def status (l : WageAttrLevy) (g : CanonGlobal) (a : Adult) (i : Nat) : PropStatus :=
  if g.entity == .company || decide (l.amountOf a ≤ 0) || !l.window.applies g.year (attrLineDate g) then .skip else
  match CondRes.all (l.conds.map (·.eval g l.country i)) with
  | .fails => .skip
  | .unknown why => .note why
  | .holds =>
    match l.unpriced with
    | some why => .note why
    | none => .go (l.amountOf a)

def baseOf (l : WageAttrLevy) (g : CanonGlobal) (a : Int) : Int :=
  l.window.share g.year (attrLineDate g) (if 0 ≤ l.cap then min a l.cap else a)

def charges (l : WageAttrLevy) (g : CanonGlobal) : List Charge :=
  g.household.adults.zipIdx.filterMap fun (a, i) =>
    match l.status g a i with
    | .go w => some (charge l.oecd l.tax w (l.baseOf g) (fun x => divR .down (x * l.rateNum) l.rateDen)
        (event := "adult " ++ toString (i + 1) ++ " wages") (level := l.level) (bearer := l.bearer)
        (statute := l.statute ++ l.window.shareNote g.year (attrLineDate g)))
    | _ => none

def notes (l : WageAttrLevy) (g : CanonGlobal) : List String :=
  g.household.adults.zipIdx.filterMap fun (a, i) =>
    match l.status g a i with
    | .note why => some (l.oecd.code ++ " " ++ l.tax ++ ": adult " ++ toString (i + 1) ++ ": not computed: " ++ why)
    | _ => none
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem status_company (l : WageAttrLevy) (g : CanonGlobal) (a : Adult) (i : Nat) (h : g.entity = .company) :
    l.status g a i = .skip := by
  unfold status; rw [h]; rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem status_unknown (l : WageAttrLevy) (g : CanonGlobal) (a : Adult) (i : Nat) (w : String)
    (h : CondRes.all (l.conds.map (·.eval g l.country i)) = .unknown w) : ∀ x, l.status g a i ≠ .go x := by
  intro x; unfold status; split
  · simp
  · rw [h]; simp
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem charges_company (l : WageAttrLevy) (g : CanonGlobal) (h : g.entity = .company) : l.charges g = [] := by
  unfold charges
  rw [List.filterMap_eq_nil_iff]
  intro p _
  simp [status_company l g _ _ h]

end WageAttrLevy

def wageAttrFamily (name : String) (ls : List WageAttrLevy) : Family :=
  { name, covers := (ls.map (·.oecd)).eraseDups, run := fun _ g _ => ls.flatMap (·.charges g) }

def wageAttrNotes (ls : List WageAttrLevy) (g : CanonGlobal) : List String := (ls.flatMap (·.notes g)).eraseDups
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem wageAttrFamily_company (name : String) (ls : List WageAttrLevy) (g : CanonGlobal) (args : List String)
    (prior : List Charge) (h : g.entity = .company) : (wageAttrFamily name ls).run args g prior = [] :=
  attrFlatMap_nil_of ls _ fun l => WageAttrLevy.charges_company l g h

/-! ## Who pays interest and dividends -/

def payerKinds : List String := ["bank", "company", "government", "fund", "individual", "other"]

inductive IncomeAttrKind where
  | interest | dividend
  deriving Repr, Inhabited, BEq

def IncomeAttrKind.key : IncomeAttrKind → String
  | .interest => "interest" | .dividend => "dividends"

def IncomeAttrKind.kind : IncomeAttrKind → IncomeKind
  | .interest => .interest | .dividend => .dividend

/-- One income item: the amount, the object holding its payer facts and that object's path, the 2.0 `foreign` flag,
its date (`""`: undated) and the charge's event. -/
structure IncomeItem where
  amount : Int
  facts : Json := Json.null
  path : String
  foreign : Bool := false
  /-- L057 D5: typed (was the ISO text) -/
  date : DateIn := .absent
  event : String
  deriving Inhabited

/-- The 1.x household's aggregate (`interest` / `dividends`, payer facts in `"incomePayers"`) and the `"incomes"`
records of the kind. -/
def incomeItems (g : CanonGlobal) (k : IncomeAttrKind) : List IncomeItem :=
  let ld := attrLineDate g
  let agg : Int := if g.entity == .company then 0 else
    match k with | .interest => g.household.interest | .dividend => g.household.dividends
  let facts : Json := match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
    | .ok o@(.obj _) => (match o.getObjVal? k.key with | .ok f@(.obj _) => f | _ => Json.null)
    | _ => Json.null
  let a : List IncomeItem := if 0 < agg then
      [{ amount := agg, facts, path := "\"incomePayers\".\"" ++ k.key ++ "\"", date := DateIn.ofString ld, event := k.key }] else []
  let js := (TaxKernel.K.«incomes».arr g.raw).toList
  a ++ g.incomes.zipIdx.filterMap fun (x, i) =>
    if x.kind == k.kind && decide (0 < x.amount) then
      let j := js.getD i Json.null
      some { amount := x.amount, facts := j, path := "\"incomes\"[" ++ toString i ++ "]", foreign := x.foreign,
             date := DateIn.ofString (match j.getObjVal? TaxKernel.K.«date».name with | .ok (.str s) => s | _ => ld), event := "income " ++ toString (i + 1) }
    else none

inductive PayerCond where
  /-- `"payer"` is one of these -/
  | payer (kinds : List String)
  | payerResident (b : Bool)
  /-- the 2.0 `"foreign"` flag of an `"incomes"` record (the aggregate is domestic) -/
  | foreign (b : Bool)
  deriving Repr, Inhabited

def PayerCond.eval (it : IncomeItem) : PayerCond → CondRes
  | .payer ks => CondRes.ofRead (it.path ++ ".\"payer\"") (readKey it.facts TaxKernel.K.«payer».name (readTextIn payerKinds)) fun r =>
      match r with | .text s => ks.contains s | _ => false
  | .payerResident b => CondRes.ofRead (it.path ++ ".\"payerResident\"") (readKey it.facts TaxKernel.K.«payerResident».name readBoolVal) (· == .flag b)
  | .foreign b => if it.foreign == b then .holds else .fails

/-- A final or withholding tax on interest or dividends whose rate depends on who pays them. One charge per item. -/
structure IncomeAttrLevy where
  oecd : Oecd := .pit
  tax : String
  kind : IncomeAttrKind
  conds : List PayerCond := []
  rateNum : Int
  rateDen : Int := 100
  /-- the rate applies while the year's total of the kind is at most this (−1: no limit); above it: listed -/
  totalAtMost : Int := -1
  aboveNote : String := "the year's total is above the limit of this rate"
  validFrom : Option CalDay := none
  validTo : Option CalDay := none
  unpriced : Option String := none
  entity : Option EntityKind := none
  level : Level := .central
  bearer : Bearer := .entity
  statute : String := ""
  deriving Inhabited

namespace IncomeAttrLevy

def window (l : IncomeAttrLevy) : AttrWindow := { validFrom := l.validFrom, validTo := l.validTo }

def forEntity (l : IncomeAttrLevy) (g : CanonGlobal) : Bool :=
  match l.entity with
  | none => true
  | some k => g.entity == k

def total (l : IncomeAttrLevy) (g : CanonGlobal) : Int := ((incomeItems g l.kind).map (·.amount)).foldl (· + ·) 0

def status (l : IncomeAttrLevy) (g : CanonGlobal) (it : IncomeItem) : PropStatus :=
  if !l.forEntity g || !l.window.applies g.year it.date.text then .skip else
  match CondRes.all (l.conds.map (·.eval it)) with
  | .fails => .skip
  | .unknown why => .note why
  | .holds =>
    if decide (0 ≤ l.totalAtMost) && decide (l.totalAtMost < l.total g) then .note l.aboveNote else
    match l.unpriced with
    | some why => .note why
    | none => .go it.amount

def charges (l : IncomeAttrLevy) (g : CanonGlobal) : List Charge :=
  (incomeItems g l.kind).filterMap fun it =>
    match l.status g it with
    | .go a => some (charge l.oecd l.tax a (l.window.share g.year it.date.text) (fun x => divR .down (x * l.rateNum) l.rateDen)
        (event := it.event) (level := l.level) (bearer := l.bearer) (statute := l.statute ++ l.window.shareNote g.year it.date.text))
    | _ => none

def notes (l : IncomeAttrLevy) (g : CanonGlobal) : List String :=
  (incomeItems g l.kind).filterMap fun it =>
    match l.status g it with
    | .note why => some (l.oecd.code ++ " " ++ l.tax ++ ": " ++ it.event ++ ": not computed: " ++ why)
    | _ => none
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem charges_noItems (l : IncomeAttrLevy) (g : CanonGlobal) (h : incomeItems g l.kind = []) : l.charges g = [] := by
  simp [charges, h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem status_unknown (l : IncomeAttrLevy) (g : CanonGlobal) (it : IncomeItem) (w : String)
    (h : CondRes.all (l.conds.map (·.eval it)) = .unknown w) : ∀ x, l.status g it ≠ .go x := by
  intro x; unfold status; split
  · simp
  · rw [h]; simp

end IncomeAttrLevy

def incomeAttrFamily (name : String) (ls : List IncomeAttrLevy) : Family :=
  { name, covers := (ls.map (·.oecd)).eraseDups, run := fun _ g _ => ls.flatMap (·.charges g) }

def incomeAttrNotes (ls : List IncomeAttrLevy) (g : CanonGlobal) : List String := (ls.flatMap (·.notes g)).eraseDups

/-! ## Disposals by acquisition date and whole years held -/

/-- `"YYYY-MM-DD"` as (year, month, day); `none` when it is not such a date. -/
def ymd? (s : String) : Option (Nat × Nat × Nat) :=
  if (parseIsoDate s).isNone then none else
  match s.splitOn "-" with
  | [a, b, c] =>
    match a.toNat?, b.toNat?, c.toNat? with
    | some y, some m, some d => some (y, m, d)
    | _, _, _ => none
  | _ => none

/-- Whole years from date `a` to date `b` (0 when `b` is before `a`); `none` when either is not a date. -/
def wholeYears (a b : String) : Option Nat :=
  match ymd? a, ymd? b with
  | some (y1, m1, d1), some (y2, m2, d2) =>
    some ((y2 : Int) - y1 - (if m2 < m1 || (m2 == m1 && d2 < d1) then 1 else 0)).toNat
  | _, _ => none

def disposalPath (i : Nat) (k : String) : String := "\"disposals\"[" ++ toString i ++ "].\"" ++ k ++ "\""

/-- A tax on the gain of a disposal whose rate depends on when the asset was acquired and how long it was held. -/
structure DisposalAttrLevy where
  oecd : Oecd := .pit
  tax : String
  /-- asset kinds taxed (`[]`: any) -/
  kinds : List AssetKind := []
  /-- the disposal's 2.0 `"listed"` flag must be this (`none`: any) -/
  listed : Option Bool := none
  /-- `acquiredFrom <= "acquired" < acquiredTo` (`none` open; L057 D5: typed days, were ISO text) -/
  acquiredFrom : Option CalDay := none
  acquiredTo : Option CalDay := none
  /-- the rate by whole years held, `(at least this many years, rateNum)` ascending; `[]`: `rateNum` -/
  heldRates : List (Nat × Int) := []
  rateNum : Int := 0
  rateDen : Int := 100
  /-- `validFrom <= sale date < validTo` (an undated sale is computed only when the window holds the whole year) -/
  validFrom : Option CalDay := none
  validTo : Option CalDay := none
  unpriced : Option String := none
  entity : Option EntityKind := none
  level : Level := .central
  bearer : Bearer := .entity
  statute : String := ""
  deriving Inhabited

/-- One disposal's outcome: not taxed, listed with the reason, or the gain with the rate and the statute's addition. -/
inductive DispStatus where
  | skip
  | note (why : String)
  | go (gain rateNum : Int) (extra : String)
  deriving Repr, Inhabited, BEq

namespace DisposalAttrLevy

def window (l : DisposalAttrLevy) : AttrWindow := { validFrom := l.validFrom, validTo := l.validTo }

def needsAcquired (l : DisposalAttrLevy) : Bool := l.acquiredFrom.isSome || l.acquiredTo.isSome || !l.heldRates.isEmpty

def forEntity (l : DisposalAttrLevy) (g : CanonGlobal) : Bool :=
  match l.entity with
  | none => true
  | some k => g.entity == k

def selects (l : DisposalAttrLevy) (g : CanonGlobal) (d : Disposal) : Bool :=
  l.forEntity g && (l.kinds.isEmpty || l.kinds.contains d.kind) &&
    (match l.listed with | none => true | some b => d.listed == b)

def heldRate (l : DisposalAttrLevy) (n : Nat) : Int :=
  l.heldRates.foldl (fun acc (k, r) => if k ≤ n then r else acc) l.rateNum

def gainOf (d : Disposal) : Int := max 0 (d.proceeds - d.cost - d.costs)

/-- The acquisition date when the levy needs it: `.ok none` (not needed), `.ok (some d)`, or the reason it is missing. -/
def acqRes (l : DisposalAttrLevy) (j : Json) (i : Nat) : Except String (Option String) :=
  if !l.needsAcquired then .ok none else
  match readKey j TaxKernel.K.«acquired».name readDateVal with
  | .text a => .ok (some a)
  | .bad v => .error (badWhy (disposalPath i "acquired") v)
  | _ => .error (absentWhy (disposalPath i "acquired"))
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem acqRes_absent (l : DisposalAttrLevy) (j : Json) (i : Nat) (hn : l.needsAcquired = true)
    (ha : readKey j TaxKernel.K.«acquired».name readDateVal = .absent) : l.acqRes j i = .error (absentWhy (disposalPath i "acquired")) := by
  simp [acqRes, hn, ha]

def status (l : DisposalAttrLevy) (g : CanonGlobal) (d : Disposal) (j : Json) (i : Nat) : DispStatus :=
  if !l.selects g d then .skip else
  match readKey j TaxKernel.K.«date».name readDateVal with
  | .bad v => .note (badWhy (disposalPath i "date") v)
  | sr =>
    let sd := match sr with | .text s => s | _ => attrLineDate g
    let dated := (dayOfYear? g.year sd).isSome
    if dated && !l.window.applies g.year sd then .skip else
    if !dated && !l.window.wholeYear g.year then .note (absentWhy (disposalPath i "date")) else
    match l.acqRes j i with
    | .error why => .note why
    | .ok a =>
      let inAcq := match a with
        | none => true
        | some s => (match l.acquiredFrom with | none => true | some b => !CalDay.textBefore s b) &&
            (match l.acquiredTo with | none => true | some b => CalDay.textBefore s b)
      if !inAcq then .skip else
      match l.unpriced with
      | some why => .note why
      | none =>
        if l.heldRates.isEmpty then .go (gainOf d) l.rateNum "" else
        match a, wholeYears (a.getD "") sd with
        | some _, some n => .go (gainOf d) (l.heldRate n) s!"; held {n} whole year(s)"
        | _, _ => .note (absentWhy (disposalPath i "date"))

def items (g : CanonGlobal) : List (Disposal × Json × Nat) :=
  let js := (TaxKernel.K.«disposals».arr g.raw).toList
  g.disposals.zipIdx.map fun (d, i) => (d, js.getD i Json.null, i)

def charges (l : DisposalAttrLevy) (g : CanonGlobal) : List Charge :=
  (items g).filterMap fun (d, j, i) =>
    match l.status g d j i with
    | .go gain r extra => some (charge l.oecd l.tax gain id (fun x => divR .down (x * r) l.rateDen)
        (event := "disposal " ++ toString (i + 1)) (disposal := some i) (level := l.level) (bearer := l.bearer) (statute := l.statute ++ extra))
    | _ => none

def notes (l : DisposalAttrLevy) (g : CanonGlobal) : List String :=
  (items g).filterMap fun (d, j, i) =>
    match l.status g d j i with
    | .note why => some (l.oecd.code ++ " " ++ l.tax ++ ": disposal " ++ toString (i + 1) ++ ": not computed: " ++ why)
    | _ => none
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem charges_noDisposals (l : DisposalAttrLevy) (g : CanonGlobal) (h : g.disposals = []) : l.charges g = [] := by
  simp [charges, items, h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem status_acqError (l : DisposalAttrLevy) (g : CanonGlobal) (d : Disposal) (j : Json) (i : Nat) (w : String)
    (h : l.acqRes j i = .error w) : ∀ x r e, l.status g d j i ≠ .go x r e := by
  intro x r e; unfold status
  repeat' split
  all_goals simp_all
  all_goals ((repeat' split) <;> simp)

end DisposalAttrLevy

def disposalAttrFamily (name : String) (ls : List DisposalAttrLevy) : Family :=
  { name, covers := (ls.map (·.oecd)).eraseDups, run := fun _ g _ => ls.flatMap (·.charges g) }

def disposalAttrNotes (ls : List DisposalAttrLevy) (g : CanonGlobal) : List String := (ls.flatMap (·.notes g)).eraseDups
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem disposalAttrFamily_noDisposals (name : String) (ls : List DisposalAttrLevy) (g : CanonGlobal) (args : List String)
    (prior : List Charge) (h : g.disposals = []) : (disposalAttrFamily name ls).run args g prior = [] :=
  attrFlatMap_nil_of ls _ fun l => DisposalAttrLevy.charges_noDisposals l g h

/-! ## Basket goods by origin (imported or local) -/

/-- A basket line's origin: its `"imported"` flag (2.1.0) when given; else its good in the top-level `"importedGoods"`
(imported) or `"localGoods"` (local); `.flag true`: imported. -/
def readOrigin (g : CanonGlobal) (j : Json) (s : Spend) : PropRead :=
  match readKey j TaxKernel.K.«imported».name readBoolVal with
  | .absent =>
    if (strList g.raw "importedGoods").contains s.good.name then .flag true
    else if (strList g.raw "localGoods").contains s.good.name then .flag false
    else .absent
  | r => r

def consumptionPath (i : Nat) (k : String) : String := "\"consumption\"[" ++ toString i ++ "].\"" ++ k ++ "\""

/-- A tax on basket goods whose rate depends on whether they are imported or made locally. A line takes the first levy
of the list that selects its good (and sub-category) and whose origin matches; a selecting levy that needs the origin
and finds none lists the line. -/
structure OriginLevy where
  oecd : Oecd := .salesTax
  tax : String
  goods : List Good := []
  subs : List String := []
  /-- `some true`: imported goods; `some false`: local goods; `none`: either (no origin needed) -/
  origin : Option Bool := none
  rateNum : Int
  rateDen : Int := 100
  /-- the rate is inside the tax-inclusive price: due = price × r / (den + r); else price × r / den -/
  inside : Bool := true
  validFrom : Option CalDay := none
  validTo : Option CalDay := none
  unpriced : Option String := none
  entity : Option EntityKind := some .household
  level : Level := .central
  bearer : Bearer := .consumer
  statute : String := ""
  deriving Inhabited

namespace OriginLevy

def window (l : OriginLevy) : AttrWindow := { validFrom := l.validFrom, validTo := l.validTo }

def forEntity (l : OriginLevy) (g : CanonGlobal) : Bool :=
  match l.entity with
  | none => true
  | some k => g.entity == k

def selects (l : OriginLevy) (s : Spend) (x : SpendX) : Bool :=
  (l.goods.isEmpty || l.goods.contains s.good) && (l.subs.isEmpty || l.subs.contains x.sub)

def dueOn (l : OriginLevy) (p : Int) : Int :=
  if l.inside then divR .down (p * l.rateNum) (l.rateDen + l.rateNum) else divR .down (p * l.rateNum) l.rateDen

end OriginLevy

/-- The levy a basket line takes and how it stands (`none`: no levy selects it). -/
def pickOrigin (g : CanonGlobal) (s : Spend) (x : SpendX) (j : Json) (i : Nat) : List OriginLevy → Option (OriginLevy × PropStatus)
  | [] => none
  | l :: rest =>
    if !l.forEntity g || !l.selects s x || decide (s.amount ≤ 0) || !l.window.applies g.year x.date.text then
      pickOrigin g s x j i rest
    else
      let st : PropStatus := match l.unpriced with
        | some why => .note why
        | none => .go (l.window.share g.year x.date.text s.amount)
      match l.origin with
      | none => some (l, st)
      | some b =>
        match readOrigin g j s with
        | .flag o => if o == b then some (l, st) else pickOrigin g s x j i rest
        | .bad v => some (l, .note (badWhy (consumptionPath i "imported") v))
        | _ => some (l, .note (absentWhy (consumptionPath i "imported")))

def originLines (g : CanonGlobal) : List ((Spend × SpendX) × Json × Nat) :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  (consumptionX g).zipIdx.map fun (sx, i) => (sx, js.getD i Json.null, i)

def originCharges (ls : List OriginLevy) (g : CanonGlobal) : List Charge :=
  (originLines g).filterMap fun ((s, x), j, i) =>
    match pickOrigin g s x j i ls with
    | some (l, .go a) => some (charge l.oecd l.tax a id l.dueOn (event := "consumption " ++ toString (i + 1)) (level := l.level)
        (bearer := l.bearer) (statute := l.statute ++ l.window.shareNote g.year x.date.text))
    | _ => none

def originNotes (ls : List OriginLevy) (g : CanonGlobal) : List String :=
  ((originLines g).filterMap fun ((s, x), j, i) =>
    match pickOrigin g s x j i ls with
    | some (l, .note why) => some (l.oecd.code ++ " " ++ l.tax ++ ": consumption " ++ toString (i + 1) ++ " (" ++ s.good.name ++
        "): not computed: " ++ why)
    | _ => none).eraseDups

def originFamily (name : String) (ls : List OriginLevy) : Family :=
  { name, covers := (ls.map (·.oecd)).eraseDups, run := fun _ g _ => originCharges ls g }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem originCharges_noConsumption (ls : List OriginLevy) (g : CanonGlobal) (h : g.consumption = []) :
    originCharges ls g = [] := by
  simp [originCharges, originLines, consumptionX, h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem pickOrigin_noOrigin (g : CanonGlobal) (s : Spend) (x : SpendX) (j : Json) (i : Nat) (l : OriginLevy)
    (rest : List OriginLevy) (hb : l.origin = some true ∨ l.origin = some false) (ho : readOrigin g j s = .absent)
    (hs : (!l.forEntity g || !l.selects s x || decide (s.amount ≤ 0) || !l.window.applies g.year x.date.text) = false) :
    pickOrigin g s x j i (l :: rest) = some (l, .note (absentWhy (consumptionPath i "imported"))) := by
  rcases hb with hb | hb <;> simp [pickOrigin, hs, hb, ho]

/-! ## A company's balance-sheet total (`"company"."assets"`, read three-valued) -/

def readCompanyAssets (j : Json) : PropRead := readIn j "company" "assets" readNumVal

/-- A levy on a company's total assets, for companies of some sectors (`company.sector`, 2.5.0). -/
structure AssetsLevy where
  oecd : Oecd := .other
  tax : String
  /-- the company's sector must be one of these (`[]`: any; needs `"company"."sector"` otherwise) -/
  sectors : List String := []
  /-- a company of one of these sectors is outside the levy (needs `"company"."sector"`) -/
  notSectors : List String := []
  ratioNum : Int := 1
  ratioDen : Int := 1
  exempt : Int := 0
  rate : PropRate := {}
  validFrom : Option CalDay := none
  validTo : Option CalDay := none
  unpriced : Option String := none
  level : Level := .central
  bearer : Bearer := .entity
  statute : String := ""
  deriving Inhabited

namespace AssetsLevy

def window (l : AssetsLevy) : AttrWindow := { validFrom := l.validFrom, validTo := l.validTo }

def sectRes (l : AssetsLevy) (g : CanonGlobal) : CondRes :=
  if l.sectors.isEmpty && l.notSectors.isEmpty then .holds else
  match companySectors g with
  | none => .unknown (absentWhy "\"company\".\"sector\"")
  | some ss =>
    if (!l.sectors.isEmpty && !ss.any l.sectors.contains) || ss.any l.notSectors.contains then .fails else .holds

def status (l : AssetsLevy) (g : CanonGlobal) : PropStatus :=
  if g.entity != .company || !l.window.applies g.year (attrLineDate g) then .skip else
  match l.sectRes g with
  | .fails => .skip
  | .unknown why => .note why
  | .holds =>
    match l.unpriced with
    | some why => .note why
    | none =>
      match readCompanyAssets g.raw with
      | .num a => .go a
      | .bad v => .note (badWhy "\"company\".\"assets\"" v)
      | _ => .note (absentWhy "\"company\".\"assets\"")

def charges (l : AssetsLevy) (g : CanonGlobal) : List Charge :=
  match l.status g with
  | .go a => [charge l.oecd l.tax a (fun b => l.window.share g.year (attrLineDate g) (relieveProp l.ratioNum l.ratioDen l.exempt b))
      l.rate.due (event := "assets") (level := l.level) (bearer := l.bearer)
      (statute := l.statute ++ l.window.shareNote g.year (attrLineDate g))]
  | _ => []

def note? (l : AssetsLevy) (g : CanonGlobal) : Option String :=
  match l.status g with
  | .note why => some (l.oecd.code ++ " " ++ l.tax ++ ": not computed: " ++ why)
  | _ => none
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem status_household (l : AssetsLevy) (g : CanonGlobal) (h : g.entity = .household) : l.status g = .skip := by
  unfold status; rw [h]; rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem charges_household (l : AssetsLevy) (g : CanonGlobal) (h : g.entity = .household) : l.charges g = [] := by
  simp [charges, status_household l g h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem status_noAssets (l : AssetsLevy) (g : CanonGlobal) (h : readCompanyAssets g.raw = .absent) (a : Int) :
    l.status g ≠ .go a := by
  unfold status
  repeat' split
  all_goals simp_all
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem charges_noAssets (l : AssetsLevy) (g : CanonGlobal) (h : readCompanyAssets g.raw = .absent) : l.charges g = [] := by
  unfold charges; split
  · rename_i a ha; exact absurd ha (l.status_noAssets g h a)
  · rfl

end AssetsLevy

def assetsLevyFamily (name : String) (ls : List AssetsLevy) : Family :=
  { name, covers := (ls.map (·.oecd)).eraseDups, run := fun _ g _ => ls.flatMap (·.charges g) }

def assetsLevyNotes (ls : List AssetsLevy) (g : CanonGlobal) : List String := (ls.filterMap (·.note? g)).eraseDups
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem assetsLevyFamily_household (name : String) (ls : List AssetsLevy) (g : CanonGlobal) (args : List String)
    (prior : List Charge) (h : g.entity = .household) : (assetsLevyFamily name ls).run args g prior = [] :=
  attrFlatMap_nil_of ls _ fun l => AssetsLevy.charges_household l g h

/-! ## The foreign-currency part of payment flows (`"flows"."foreignCurrencyBp"`) -/

def readFxBp (j : Json) : PropRead :=
  match flowsObj? j with
  | some o => readKey o TaxKernel.K.«foreignCurrencyBp».name readBpVal
  | none => .absent

/-- Every flow amount of the object times `bp / 10000`, rounded down (other keys unchanged). -/
def scaleFlowsBy (bp : Int) (o : Json) : Json :=
  Flow.all.foldl (fun acc f =>
    match acc, acc.getObjVal? f.key with
    | .obj _, .ok (.num n) => acc.setObjVal! f.key (toJson (divR .down (numToInt n * bp) 10000))
    | _, _ => acc) o

/-- The line with its flows reduced to their foreign-currency part. -/
def withFxFlows (g : CanonGlobal) (bp : Int) : CanonGlobal :=
  match g.raw, flowsObj? g.raw with
  | .obj _, some o => { g with raw := g.raw.setObjVal! TaxKernel.K.«flows».name (scaleFlowsBy bp o) }
  | _, _ => g

/-- A `FlowLevy` (2.14.0) on the foreign-currency part of the flows only. -/
structure FxFlowLevy where
  levy : FlowLevy
  deriving Inhabited

namespace FxFlowLevy

def fxPath : String := "\"flows\".\"foreignCurrencyBp\""

def charges (l : FxFlowLevy) (g : CanonGlobal) : List Charge :=
  match readFxBp g.raw with
  | .num bp => (l.levy.charges (withFxFlows g bp)).map fun c =>
      { c with statute := c.statute ++ s!"; the foreign-currency part {bp}/10000 of the flows" }
  | _ => []

def note? (l : FxFlowLevy) (g : CanonGlobal) : Option String :=
  match readFxBp g.raw with
  | .num bp => l.levy.note? (withFxFlows g bp)
  | r =>
    match l.levy.note? g with
    | some n => some n
    | none =>
      if l.levy.forEntity g && l.levy.applies g.year (flowsDate g.raw) && (flowAmount? g l.levy.flow).isSome then
        some (l.levy.oecd.code ++ " " ++ l.levy.tax ++ ": not computed: " ++
          (match r with | .bad v => badWhy fxPath v | _ => absentWhy fxPath))
      else none
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem charges_noFx (l : FxFlowLevy) (g : CanonGlobal) (h : readFxBp g.raw = .absent) : l.charges g = [] := by
  simp [charges, h]

end FxFlowLevy

def fxFlowFamily (name : String) (ls : List FxFlowLevy) : Family :=
  { name, covers := (ls.map (·.levy.oecd)).eraseDups, run := fun _ g _ => ls.flatMap (·.charges g) }

def fxFlowNotes (ls : List FxFlowLevy) (g : CanonGlobal) : List String := (ls.filterMap (·.note? g)).eraseDups
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem fxFlowFamily_noFx (name : String) (ls : List FxFlowLevy) (g : CanonGlobal) (args : List String)
    (prior : List Charge) (h : readFxBp g.raw = .absent) : (fxFlowFamily name ls).run args g prior = [] :=
  attrFlatMap_nil_of ls _ fun l => FxFlowLevy.charges_noFx l g h

def kernelVersionAttributes : String := "TaxKernel 2.17.0 (2026-11-23)"

end TaxKernel.Global
