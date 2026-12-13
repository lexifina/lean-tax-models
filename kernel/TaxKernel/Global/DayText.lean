/-!
# TaxKernel.Global.DayText: calendar days and the readers of their text (moved out of `TaxKernel.Global2.Basket`,
reviewer D7 2026-12-12)

`CalDay` (a real day of a real month), its canonical text `CalDay.iso` (`YYYY-MM-DD`), the strict reader `CalDay.ofIso?`
with its two round-trip theorems (reviewer D5), and the lenient reader of input dates `CalDay.ofText?`. They sit below
`TaxKernel.Global.LineGuard`, so the `"assumedInputs"` report can name an input date that is not a day. The names are
unchanged (`TaxKernel.Global.…`); `TaxKernel.Global2.Basket` imports them through `TaxKernel.Global`.
-/

namespace TaxKernel.Global

def isLeapYear (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- Days in month `m` (1 … 12) of year `y` (0 outside 1 … 12). -/
def monthLen (y m : Nat) : Nat :=
  [31, if isLeapYear y then 29 else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31].getD (m - 1) 0

/-- **A calendar day** (L058/L057, reviewer D4 2026-12-12): the typed form of a `"YYYY-MM-DD"` bound of a validity window.
Month and day are checked when the value is built (`by decide` on the literal), so a table cannot hold an impossible or
misspelt date; as a String such a bound was read as no date at all (an open window, `startDay`/`endDay`). -/
structure CalDay where
  y : Nat
  m : Nat
  d : Nat
  valid : 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ monthLen y m := by decide
  deriving Repr

/-- 1 January 2000, only so that structures holding a `CalDay` can derive `Inhabited`. -/
instance : Inhabited CalDay := ⟨⟨2000, 1, 1, by decide⟩⟩

/-- **A typed calendar day from its literal parts** (L057, reviewer D5 2026-12-12): `CalDay.ymd 2026 7 1` is 1 July 2026;
an impossible day (month 13, 30 February …) does not compile (`by decide`). Tables write their date bounds this way. -/
def CalDay.ymd (y m d : Nat) (h : 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ monthLen y m := by decide) : CalDay := ⟨y, m, d, h⟩

/-! ### The documented text format `YYYY-MM-DD`, proved to round-trip (L057, reviewer D5 2026-12-12)
`CalDay.iso` prints four year digits, two month and two day digits; `CalDay.ofIso?` reads exactly that format (ten
characters, ASCII digits, `-` at positions 5 and 8, a real day of a real month) and nothing else. Proved below:
`ofIso? x.iso = some x` for every day of years 0–9999, and `ofIso? s = some x → x.iso = s` (it accepts only the
canonical text, so on accepted texts string order is day order). -/

/-- The character of the decimal digit `n % 10`. -/
def digitChar (n : Nat) : Char :=
  match n % 10 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

/-- The value of an ASCII decimal digit. -/
def charDigit? (c : Char) : Option Nat :=
  if c = '0' then some 0 else if c = '1' then some 1 else if c = '2' then some 2 else if c = '3' then some 3
  else if c = '4' then some 4 else if c = '5' then some 5 else if c = '6' then some 6 else if c = '7' then some 7
  else if c = '8' then some 8 else if c = '9' then some 9 else none

-- provenance: property (a property of the parser for all inputs; not a check of the law's figures)
theorem digitChar_mod (n : Nat) : digitChar (n % 10) = digitChar n := by simp [digitChar]

-- provenance: property (a property of the parser for all inputs; not a check of the law's figures)
theorem digitChar_congr {n k : Nat} (h : n % 10 = k % 10) : digitChar n = digitChar k := by
  rw [← digitChar_mod n, ← digitChar_mod k, h]

-- provenance: property (a property of the parser for all inputs; not a check of the law's figures)
theorem charDigit?_digitChar (n : Nat) : charDigit? (digitChar n) = some (n % 10) := by
  have h : n % 10 < 10 := Nat.mod_lt _ (by decide)
  rw [← digitChar_mod]
  generalize n % 10 = k at h ⊢
  match k, h with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl

-- provenance: property (a property of the parser for all inputs; not a check of the law's figures)
theorem charDigit?_lt {c : Char} {k : Nat} (h : charDigit? c = some k) : k < 10 := by
  unfold charDigit? at h
  split at h
  · injection h with h; omega
  split at h
  · injection h with h; omega
  split at h
  · injection h with h; omega
  split at h
  · injection h with h; omega
  split at h
  · injection h with h; omega
  split at h
  · injection h with h; omega
  split at h
  · injection h with h; omega
  split at h
  · injection h with h; omega
  split at h
  · injection h with h; omega
  split at h
  · injection h with h; omega
  · simp at h

-- provenance: property (a property of the parser for all inputs; not a check of the law's figures)
theorem digitChar_of_charDigit? {c : Char} {k : Nat} (h : charDigit? c = some k) : digitChar k = c := by
  unfold charDigit? at h
  split at h
  · injection h with h; subst h; rename_i e; exact e.symm
  split at h
  · injection h with h; subst h; rename_i e; exact e.symm
  split at h
  · injection h with h; subst h; rename_i e; exact e.symm
  split at h
  · injection h with h; subst h; rename_i e; exact e.symm
  split at h
  · injection h with h; subst h; rename_i e; exact e.symm
  split at h
  · injection h with h; subst h; rename_i e; exact e.symm
  split at h
  · injection h with h; subst h; rename_i e; exact e.symm
  split at h
  · injection h with h; subst h; rename_i e; exact e.symm
  split at h
  · injection h with h; subst h; rename_i e; exact e.symm
  split at h
  · injection h with h; subst h; rename_i e; exact e.symm
  · simp at h

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem monthLen_le (y m : Nat) : monthLen y m ≤ 31 := by
  unfold monthLen
  generalize isLeapYear y = b
  generalize m - 1 = i
  cases b <;> (rcases i with _|_|_|_|_|_|_|_|_|_|_|_|i <;> simp)

/-- Its ten characters `YYYY-MM-DD` (the year's last four digits). -/
def CalDay.isoChars (x : CalDay) : List Char :=
  [digitChar (x.y / 1000), digitChar (x.y / 100), digitChar (x.y / 10), digitChar x.y, '-',
   digitChar (x.m / 10), digitChar x.m, '-', digitChar (x.d / 10), digitChar x.d]

/-- Its `"YYYY-MM-DD"` text (D5: built from digits, the same text as before for years 1000–9999). -/
def CalDay.iso (x : CalDay) : String := String.ofList x.isoChars

/-- The day a ten-character `YYYY-MM-DD` text names, if it is one. -/
def CalDay.ofChars? : List Char → Option CalDay
  | [a, b, c, d, '-', e, f, '-', g, h] =>
    match charDigit? a, charDigit? b, charDigit? c, charDigit? d, charDigit? e, charDigit? f, charDigit? g,
        charDigit? h with
    | some a, some b, some c, some d, some e, some f, some g, some h =>
      let y := 1000 * a + 100 * b + 10 * c + d
      let m := 10 * e + f
      let dd := 10 * g + h
      if hv : 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ dd ∧ dd ≤ monthLen y m then some ⟨y, m, dd, hv⟩ else none
    | _, _, _, _, _, _, _, _ => none
  | _ => none

/-- **The validating reader of a `"YYYY-MM-DD"` text**: `none` for anything else (`"2026-7-1"`, `"2026-02-30"`, …). -/
def CalDay.ofIso? (s : String) : Option CalDay := CalDay.ofChars? s.toList

-- provenance: property (a property of the parser for all inputs; not a check of the law's figures)
/-- Printing then reading gives the day back (years 0–9999). -/
theorem CalDay.ofIso?_iso (x : CalDay) (hy : x.y < 10000) : CalDay.ofIso? x.iso = some x := by
  obtain ⟨y, m, d, hv⟩ := x
  simp only at hy
  have hd := monthLen_le y m
  have e1 : 1000 * (y / 1000 % 10) + 100 * (y / 100 % 10) + 10 * (y / 10 % 10) + y % 10 = y := by omega
  have e2 : 10 * (m / 10 % 10) + m % 10 = m := by omega
  have e3 : 10 * (d / 10 % 10) + d % 10 = d := by omega
  simp only [CalDay.ofIso?, CalDay.iso, String.toList_ofList, CalDay.isoChars, CalDay.ofChars?, charDigit?_digitChar]
  simp only [e1, e2, e3, dite_eq_left hv]

-- provenance: property (a property of the parser for all inputs; not a check of the law's figures)
/-- Reading accepts only the canonical text: what it reads prints back as the same string. -/
theorem CalDay.iso_ofIso? {s : String} {x : CalDay} (h : CalDay.ofIso? s = some x) : x.iso = s := by
  unfold CalDay.ofIso? at h
  rw [← String.ofList_toList (s := s)]
  unfold CalDay.iso
  congr 1
  generalize s.toList = l at h ⊢
  unfold CalDay.ofChars? at h
  split at h
  next a b c d e f g hh =>
    split at h
    next a' b' c' d' e' f' g' h' ha hb hc hd he hf hg hh' =>
      dsimp only at h
      split at h
      next hv =>
        injection h with h; subst h
        have la := charDigit?_lt ha; have lb := charDigit?_lt hb; have lc := charDigit?_lt hc
        have ld := charDigit?_lt hd; have le := charDigit?_lt he; have lf := charDigit?_lt hf
        have lg := charDigit?_lt hg; have lh := charDigit?_lt hh'
        rw [← digitChar_of_charDigit? ha, ← digitChar_of_charDigit? hb, ← digitChar_of_charDigit? hc,
          ← digitChar_of_charDigit? hd, ← digitChar_of_charDigit? he, ← digitChar_of_charDigit? hf,
          ← digitChar_of_charDigit? hg, ← digitChar_of_charDigit? hh']
        simp only [CalDay.isoChars, List.cons.injEq, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | exact digitChar_congr (by omega)
      next => simp at h
    next => simp at h
  next => simp at h

/-! ### The lenient reader of input dates (reviewer D7 2026-12-12; audit RG2 regression DATE-STRICT)
Input dates (`DateIn.ofString`, `readDateVal`) are read with `CalDay.ofText?`: the documented `YYYY-MM-DD`, and the same
date written with a one-digit month or day (`2026-9-30`, `2026-10-1`, `2026-9-3`), which the published release read
(through `parseIsoDate`) and which the strict reader had made unreadable (5a624791c, d9b2a3f33). The year has four
digits; the month and the day are still checked against the calendar, so `2026-02-29`, `2026-2-29`, `2026-13-1` and
`2026-4-31` are not days. On canonical text it is the strict reader (`CalDay.ofText?_of_ofIso?`), so the round trip
(`CalDay.ofIso?_iso`, `CalDay.iso_ofIso?`) holds for it on every canonical string (`CalDay.ofText?_iso`). -/

/-- A four-digit year from its four characters. -/
def year4? (a b c d : Char) : Option Nat :=
  match charDigit? a, charDigit? b, charDigit? c, charDigit? d with
  | some a, some b, some c, some d => some (1000 * a + 100 * b + 10 * c + d)
  | _, _, _, _ => none

/-- A two-digit number from its two characters. -/
def digits2? (a b : Char) : Option Nat :=
  match charDigit? a, charDigit? b with
  | some a, some b => some (10 * a + b)
  | _, _ => none

/-- The day `y`-`m`-`d` when month and day are given and name a real day of year `y`. -/
def CalDay.ofParts? (y : Nat) : Option Nat → Option Nat → Option CalDay
  | some m, some d => if hv : 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ monthLen y m then some ⟨y, m, d, hv⟩ else none
  | _, _ => none

/-- `YYYY-M-D`, `YYYY-M-DD` or `YYYY-MM-D` (eight or nine characters): the day it names, if it is one. -/
def CalDay.ofShortChars? : List Char → Option CalDay
  | [a, b, c, d, '-', e, '-', g] => (year4? a b c d).bind fun y => CalDay.ofParts? y (charDigit? e) (charDigit? g)
  | [a, b, c, d, '-', e, '-', g, h] => (year4? a b c d).bind fun y => CalDay.ofParts? y (charDigit? e) (digits2? g h)
  | [a, b, c, d, '-', e, f, '-', g] => (year4? a b c d).bind fun y => CalDay.ofParts? y (digits2? e f) (charDigit? g)
  | _ => none

/-- **The lenient reader of an input date**: ten characters are read by the strict reader (`CalDay.ofChars?`), eight
or nine by `CalDay.ofShortChars?` (a one-digit month or day); anything else is not a day. -/
def CalDay.ofText? (s : String) : Option CalDay :=
  if s.toList.length = 10 then CalDay.ofChars? s.toList else CalDay.ofShortChars? s.toList

-- provenance: property (a property of the parser for all inputs; not a check of the law's figures)
/-- The strict reader accepts only ten characters. -/
theorem CalDay.ofChars?_length {l : List Char} {x : CalDay} (h : CalDay.ofChars? l = some x) : l.length = 10 := by
  unfold CalDay.ofChars? at h
  split at h
  · rfl
  · simp at h

-- provenance: property (a property of the parser for all inputs; not a check of the law's figures)
/-- **The lenient reader agrees with the strict one on canonical strings**: whatever `ofIso?` reads, `ofText?` reads
as the same day. -/
theorem CalDay.ofText?_of_ofIso? {s : String} {x : CalDay} (h : CalDay.ofIso? s = some x) :
    CalDay.ofText? s = some x := by
  unfold CalDay.ofIso? at h
  unfold CalDay.ofText?
  rw [ite_eq_left (CalDay.ofChars?_length h)]
  exact h

-- provenance: property (a property of the parser for all inputs; not a check of the law's figures)
/-- The round trip for the lenient reader: the canonical text of a day (years 0–9999) reads back as that day. -/
theorem CalDay.ofText?_iso (x : CalDay) (hy : x.y < 10000) : CalDay.ofText? x.iso = some x :=
  CalDay.ofText?_of_ofIso? (CalDay.ofIso?_iso x hy)

-- provenance: property (a property of the parser for all inputs; not a check of the law's figures)
/-- On ten characters the lenient reader is the strict one, so what it reads there is canonical (`CalDay.iso_ofIso?`). -/
theorem CalDay.ofText?_ten {s : String} (h : s.toList.length = 10) : CalDay.ofText? s = CalDay.ofIso? s := by
  unfold CalDay.ofText? CalDay.ofIso?
  rw [ite_eq_left h]

-- provenance: regression (fixed texts; one-digit months and days read, impossible or misspelt days not)
#guard [("2026-9-30", (2026, 9, 30)), ("2026-10-1", (2026, 10, 1)), ("2026-9-3", (2026, 9, 3)), ("2026-09-3", (2026, 9, 3)),
    ("2026-9-03", (2026, 9, 3)), ("2024-2-29", (2024, 2, 29)), ("2026-12-31", (2026, 12, 31))].all fun (s, ymd) =>
  (CalDay.ofText? s).map (fun x => (x.y, x.m, x.d)) == some ymd
#guard ["2026-02-29", "2026-2-29", "2026-13-1", "2026-0-10", "2026-4-31", "2026-04-31", "2026-1-", "2026--1", "26-1-1",
    "2026/1/1", "2026-1-1 ", "2026-001-01", "2026-1-001", "+026-1-1", "2026-1-0", "", "2026-1", "01.10.2026"].all
  fun s => (CalDay.ofText? s).isNone

end TaxKernel.Global
