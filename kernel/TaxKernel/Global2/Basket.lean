import TaxKernel.Global
import TaxKernel.Global.DayText
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# TaxKernel.Global2.Basket (2.1.0): dates and per-line extras of the consumption basket

Kernel 2.1 adds parts without changing any 2.0 name or signature, so the extra facts a statute needs about a basket
line are read from the line itself (`g.raw`, the whole input line, keeps every field), not added to `Spend`:

| JSON field on a `consumption` line | `SpendX` field | used by |
|---|---|---|
| `"date": "YYYY-MM-DD"` (else the line's top-level `"date"`) | `date` | `DatedVat`, `ExciseRule.validFrom/validTo` |
| `"massG"` grams (thousandths of a kg) | `massG` (−1: not given) | `ExciseRule.perKgNum` (per kg / per tonne) |
| `"platoBp"` degree Plato × 100 (12 °P = 1200) | `platoBp` | `ExciseRule.perPlatoNum` (beer per hl and degree) |
| `"sugarMg100ml"` mg of sugar per 100 ml (5 g = 5000) | `sugarMg100ml` | `ExciseRule.sugarBands` |
| `"sub"` a sub-category (`"sweetenedDrinks"`, `"energyDrinks"`, …) | `sub` | `ExciseRule.sub` |
| `"imported": true` (else the good is in the top-level `"importedGoods"`) | `imported` | `ExciseRule.imported` |

`consumptionX g` pairs each `Spend` of `g.consumption` with its extras (`consumptionX_fst`: the spends are exactly
`g.consumption`); an entity built in Lean without `raw` gets the defaults.

Dates are ISO strings; `dayOfYear? year s` is the number of days of `year` before `s` (a date in an earlier year is 0,
a later year the whole year); `scaleDays a d n` is the share `a × d / n` of an amount for `d` days of an `n`-day year
(`scaleDays_full`: the whole year changes nothing).
-/

namespace TaxKernel.Global
open Lean TaxKernel

/-! ## Dates -/

def daysInYear (y : Nat) : Nat := if isLeapYear y then 366 else 365

/-- Days of the year before the first day of month `m` (1 … 12). -/
def daysBeforeMonth (leap : Bool) (m : Nat) : Nat :=
  [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334].getD (m - 1) 0 + (if leap && 2 < m then 1 else 0)

/-- `"YYYY-MM-DD"` → (year, days of that year before the date); `none` when it is not such a date. -/
def parseIsoDate (s : String) : Option (Nat × Nat) :=
  match s.splitOn "-" with
  | [ys, ms, ds] =>
    match ys.toNat?, ms.toNat?, ds.toNat? with
    | some y, some m, some d =>
      if 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ 31 then some (y, daysBeforeMonth (isLeapYear y) m + d - 1) else none
    | _, _, _ => none
  | _ => none

/-- Days of `year` before the date `s` (0 … days in the year; an earlier year gives 0, a later year the whole year);
`none` when `s` is not a date. -/
def dayOfYear? (year : Nat) (s : String) : Option Nat :=
  (parseIsoDate s).map fun (y, d) =>
    if y < year then 0 else if year < y then daysInYear year else min d (daysInYear year)

/-- A start date: `""` (or no date) is the first day of the year. -/
def startDay (year : Nat) (s : String) : Nat := (dayOfYear? year s).getD 0

/-- An end date (exclusive): `""` (or no date) is the end of the year. -/
def endDay (year : Nat) (s : String) : Nat := (dayOfYear? year s).getD (daysInYear year)

-- `isLeapYear`, `monthLen`, `CalDay`, its text `CalDay.iso` and the readers `CalDay.ofIso?` (strict) and `CalDay.ofText?`
-- (lenient, for input dates) are in `TaxKernel.Global.DayText` (moved by reviewer D7 2026-12-12, so `LineGuard` can use them).

instance : DecidableEq CalDay := fun a b =>
  if h : a.y = b.y ∧ a.m = b.m ∧ a.d = b.d then
    isTrue (by obtain ⟨y, m, d, _⟩ := a; obtain ⟨y', m', d', _⟩ := b; obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
  else isFalse (by intro e; subst e; exact h ⟨rfl, rfl, rfl⟩)

/-- Its place in time: `y·10000 + m·100 + d` (the order of days; the same number as `dayOrd`). -/
def CalDay.ord (x : CalDay) : Nat := x.y * 10000 + x.m * 100 + x.d
instance : LT CalDay := ⟨fun a b => a.ord < b.ord⟩
instance : LE CalDay := ⟨fun a b => a.ord ≤ b.ord⟩
instance (a b : CalDay) : Decidable (a < b) := inferInstanceAs (Decidable (a.ord < b.ord))
instance (a b : CalDay) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.ord ≤ b.ord))

/-- A day given as input text against a typed bound: strictly before it. Text that is not a canonical day (the
readers admit none) is compared as text with the bound's, as before. -/
def CalDay.textBefore (s : String) (b : CalDay) : Bool :=
  match CalDay.ofIso? s with
  | some a => decide (a < b)
  | none => decide (s < b.iso)

-- provenance: regression (fixed texts; the strict reader against the lax one it backs)
#guard ["2026-01-01", "2024-02-29", "2026-12-31", "1999-07-04"].all fun s => (CalDay.ofIso? s).map CalDay.iso == some s
#guard ["2026-02-29", "2026-7-1", "2026-13-01", "2026-00-10", "26-01-01", "2026/01/01", "2026-01-32", "", "2026-01-01 "].all
  fun s => (CalDay.ofIso? s).isNone
#guard [("2025-12-31", "2026-01-01"), ("2026-01-31", "2026-02-01"), ("2026-02-28", "2026-03-01")].all fun (a, b) =>
  match CalDay.ofIso? a, CalDay.ofIso? b with
  | some x, some y => decide (x < y) && decide (a < b)
  | _, _ => false

/-- **An input date** (L057, reviewer D5 2026-12-12): absent (no key or `""`), a real day in the documented format, a real
day written with a one-digit month or day (reviewer D7 2026-12-12: `"2026-9-30"`, read as the day as the release read it,
the text kept as written), or a text that is not a day (kept to name it in the report: `"assumedInputs"`,
`LineGuard.dateNote`; `DateIn.bad_reported`). Built by `DateIn.ofString`, which loses nothing (`DateIn.text_ofString`). -/
inductive DateIn where
  | absent
  | day (d : CalDay)
  | unpadded (d : CalDay) (text : String)
  | bad (text : String)
  deriving Repr, Inhabited, DecidableEq

/-- Reads an input date: `""` is absent; canonical text is the day (`CalDay.ofIso?`); a one-digit month or day is the
day it names, the text kept (`CalDay.ofText?`); anything else, including an impossible day (`2026-02-29`), is `bad`: no
rule reads it as a date (an undated line), and `"assumedInputs"` names it. -/
def DateIn.ofString (s : String) : DateIn :=
  if s = "" then .absent else
  match CalDay.ofIso? s with
  | some d => .day d
  | none => match CalDay.ofText? s with
    | some d => .unpadded d s
    | none => .bad s

/-- The text it was read from. -/
def DateIn.text : DateIn → String
  | .absent => "" | .day d => d.iso | .unpadded _ s => s | .bad s => s

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
theorem DateIn.text_ofString (s : String) : (DateIn.ofString s).text = s := by
  unfold DateIn.ofString
  split
  · rename_i h; simp [DateIn.text, h]
  · split
    · rename_i d hd; simp only [DateIn.text]; exact CalDay.iso_ofIso? hd
    · split <;> rfl

/-- The day it names, if it is one (written canonically or with a one-digit month or day). -/
def DateIn.day? : DateIn → Option CalDay
  | .day d | .unpadded d _ => some d | _ => none

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
/-- **The lenient reading agrees with the strict one on canonical text** (reviewer D7): canonical text is `.day`, exactly
as the strict reader gave it. -/
theorem DateIn.ofString_iso {s : String} {x : CalDay} (h : CalDay.ofIso? s = some x) : DateIn.ofString s = .day x := by
  have hs : s ≠ "" := by
    intro e; subst e
    have hl := CalDay.ofChars?_length h
    simp at hl
  unfold DateIn.ofString
  simp [hs, h]

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
/-- Every text the lenient reader reads as a day is that day as an input date. -/
theorem DateIn.day?_ofString {s : String} {x : CalDay} (h : CalDay.ofText? s = some x) :
    (DateIn.ofString s).day? = some x := by
  unfold DateIn.ofString
  split
  · rename_i e; subst e; simp [CalDay.ofText?, CalDay.ofShortChars?] at h
  · split
    · rename_i d hd; rw [CalDay.ofText?_of_ofIso? hd] at h; simp [DateIn.day?, h]
    · simp [h, DateIn.day?]

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
/-- **A date that is not a day is reported** (reviewer D7, RG2 DATE-STRICT): whenever the reader gives `bad`, the
`"assumedInputs"` note for its text exists. -/
theorem DateIn.bad_reported (path t b : String) (h : DateIn.ofString t = .bad b) : (dateNote path t).isSome := by
  unfold DateIn.ofString at h
  split at h
  · cases h
  · rename_i hne
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hn
        simp [dateNote, hne, hn]

/-- `(year, month, day)` of a real day. -/
def DateIn.ymd? : DateIn → Option (Nat × Nat × Nat)
  | .day d | .unpadded d _ => some (d.y, d.m, d.d) | _ => none
/-- Its place in time (`CalDay.ord`) when it is a real day. -/
def DateIn.ord? : DateIn → Option Nat
  | .day d | .unpadded d _ => some d.ord | _ => none
/-- It is the day `y-m-d`. -/
def DateIn.isDay (y m d : Nat) (x : DateIn) : Bool := x.ymd? == some (y, m, d)

/-- **An identifier from the input** (an application, ticket, draw, payer, recipient …; L057, reviewer D5 2026-12-12):
compared for equality only (grouping, deduplication) and printed, never read as rule text. A structure, so text
cannot be passed for it nor it for text. -/
structure RecordId where
  val : String
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable
instance : ToString RecordId := ⟨RecordId.val⟩
/-- Not given (the empty text). -/
def RecordId.blank (r : RecordId) : Bool := r.val.trimAscii.isEmpty

/-- Days of its own year before it (as `parseIsoDate` on its text). -/
def CalDay.before (x : CalDay) : Nat := daysBeforeMonth (isLeapYear x.y) x.m + x.d - 1

/-- Days of `year` before the day (0 … days in the year; an earlier year gives 0, a later year the whole year), as
`dayOfYear?` on its text. -/
def CalDay.ofYear (year : Nat) (x : CalDay) : Nat :=
  if x.y < year then 0 else if year < x.y then daysInYear year else min x.before (daysInYear year)

/-- A start bound: `none` (open) is the first day of the year. -/
def startDayOf (year : Nat) : Option CalDay → Nat
  | none => 0
  | some x => x.ofYear year

/-- An end bound (exclusive): `none` (open) is the end of the year. -/
def endDayOf (year : Nat) : Option CalDay → Nat
  | none => daysInYear year
  | some x => x.ofYear year

/-- Days of `year` before it (`CalDay.ofYear`, as `dayOfYear?` on its text) when it is a real day. -/
def DateIn.dayOfYear? (year : Nat) : DateIn → Option Nat
  | .day d | .unpadded d _ => some (d.ofYear year) | _ => none

-- provenance: regression (every day of 2024-2027 in its four spellings, padded or not; reviewer D7: the typed reading of
-- `DateIn.ofString` against the release's `dayOfYear?` on the same text, so a valid date gives the release's day)
#guard [2024, 2025, 2026, 2027].all fun y => (List.range 12).all fun m0 => (List.range (monthLen y (m0 + 1))).all fun d0 =>
  let p (n : Nat) := (if n < 10 then "0" else "") ++ toString n
  [s!"{y}-{m0 + 1}-{d0 + 1}", s!"{y}-{p (m0 + 1)}-{d0 + 1}", s!"{y}-{m0 + 1}-{p (d0 + 1)}", s!"{y}-{p (m0 + 1)}-{p (d0 + 1)}"].all
    fun t => [2025, 2026].all fun yr => (DateIn.ofString t).dayOfYear? yr == dayOfYear? yr t && (DateIn.ofString t).text == t

-- provenance: regression (fixed texts: canonical, unpadded, impossible)
#guard DateIn.ofString "2026-09-30" == .day (CalDay.ymd 2026 9 30) &&
  DateIn.ofString "2026-9-30" == .unpadded (CalDay.ymd 2026 9 30) "2026-9-30" &&
  DateIn.ofString "2026-02-29" == .bad "2026-02-29" && DateIn.ofString "" == .absent

-- provenance: property (a property of the type for all values; not a check of the law's figures)
/-- Every `CalDay` is a day of its month. -/
theorem CalDay.day_le (x : CalDay) : 1 ≤ x.d ∧ x.d ≤ monthLen x.y x.m := ⟨x.valid.2.2.1, x.valid.2.2.2⟩

-- provenance: regression (fixed days; the typed reading against the String reading it replaces)
#guard [(⟨2026, 1, 1, by decide⟩ : CalDay), ⟨2026, 3, 1, by decide⟩, ⟨2024, 3, 1, by decide⟩, ⟨2024, 12, 31, by decide⟩,
    ⟨2025, 7, 1, by decide⟩, ⟨2027, 2, 28, by decide⟩].all fun x =>
  [2024, 2025, 2026, 2027].all fun yr => dayOfYear? yr x.iso == some (x.ofYear yr)

/-- The share of an amount for `d` days of an `n`-day year, rounded down; the whole year (`d = n`) is the amount. -/
def scaleDays (a : Int) (d n : Nat) : Int := if d = n then a else divR .down (a * d) n
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem scaleDays_full (a : Int) (n : Nat) : scaleDays a n n = a := by simp [scaleDays]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem scaleDays_nonneg (a : Int) (d n : Nat) (ha : 0 ≤ a) : 0 ≤ scaleDays a d n := by
  unfold scaleDays; split
  · exact ha
  · simp only [divR]; exact Int.ediv_nonneg (Int.mul_nonneg ha (by omega)) (by omega)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A part of the year never carries more than the amount. -/
theorem scaleDays_le (a : Int) (d n : Nat) (ha : 0 ≤ a) (hd : d ≤ n) : scaleDays a d n ≤ a := by
  unfold scaleDays; split
  · omega
  · simp only [divR]
    by_cases hn : n = 0
    · subst hn; simp; exact ha
    · have hn' : (0 : Int) < n := by omega
      apply Int.ediv_le_of_le_mul hn'
      have : a * (d : Int) ≤ a * (n : Int) := Int.mul_le_mul_of_nonneg_left (by omega) ha
      exact this

/-! ## Per-line extras -/

/-- Facts about a basket line beyond `Spend` (read from the line's JSON). -/
structure SpendX where
  /-- the line's date (`absent`: undated, spread over the year; `bad`: text that is not a day, reported); L057 D5: was
  the ISO text -/
  date : DateIn := .absent
  /-- mass of the line in grams (thousandths of a kg); −1: not given (the rule's statutory mass per unit is used) -/
  massG : Int := -1
  /-- extract of beer, degree Plato × 100 -/
  platoBp : Int := 0
  /-- sugar, mg per 100 ml -/
  sugarMg100ml : Int := 0
  /-- sub-category of the good (`"sweetenedDrinks"`, `"energyDrinks"`, …; `""`: none) -/
  sub : String := ""
  /-- imported (else local production) -/
  imported : Bool := false
  deriving Repr, Inhabited, BEq

/-- The extras of one consumption line; `date` and `imported` are the entity-level defaults. -/
def SpendX.ofJson (j : Json) (date : String := "") (imported : Bool := false) : SpendX :=
  { date := DateIn.ofString (TaxKernel.K.«date».str j date), massG := TaxKernel.K.«massG».int j (-1), platoBp := TaxKernel.K.«platoBp».int j,
    sugarMg100ml := TaxKernel.K.«sugarMg100ml».int j, sub := TaxKernel.K.«sub».str j, imported := TaxKernel.K.«imported».bool j imported }

/-- Each basket line with its extras, in basket order. -/
def consumptionX (g : CanonGlobal) : List (Spend × SpendX) :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  let date := (g.str? "date").getD ""
  let imp := strList g.raw "importedGoods"
  g.consumption.zipIdx.map fun (s, i) => (s, SpendX.ofJson (js.getD i Json.null) date (imp.contains s.good.name))
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem consumptionX_fst (g : CanonGlobal) : (consumptionX g).map Prod.fst = g.consumption := by
  simp [consumptionX, List.map_map, Function.comp_def]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem consumptionX_length (g : CanonGlobal) : (consumptionX g).length = g.consumption.length := by
  simp [consumptionX]

end TaxKernel.Global
