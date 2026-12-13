import TaxKernel.Global.Run
import TaxKernel.Global2.Basket

/-!
# TaxKernel.Global2.Dated (2.10.0, 2026-11-22): values with the dates they are in force from

A parameter that changes over time is a list of **versions**, each in force from a date (`YYYY-MM-DD`) with its source:

    def plSpirits : Dated Int := versions [("2025-01-01", 7991), ("2026-01-01", 8391)]
    plSpirits.at "2026-03-01" = some 8391          -- the latest version that started on or before the date
    plSpirits.at "2024-12-31" = none               -- before the first version: not known (never a guess)

`Dated.at` takes the version with the latest start on or before the date (of two with the same start, the later in the
list). Theorems: **a version dated after `d` never changes the value at `d`**, wherever it is inserted
(`at_insert_later`, `at_append_later`); **a single version is constant** from its start (`at_single`,
`at_single_const`) and unknown before it (`at_single_before`). A version whose start is malformed counts from the
beginning of time (`dateKey` 0): check starts with `Dated.wellFormed` in a `#guard`.

`Family.dated` picks a whole family by the line's event date (`lineWhen`: the line's `"date"`, else 1 July of its tax
year), for a tax whose rules change on a date inside a year when no dated kernel part (DatedVat, ExciseRule windows,
Customs windows) covers it.
-/

namespace TaxKernel.Global
open Lean TaxKernel

/-- One version of a value: in force from `start` (`YYYY-MM-DD`), with the provision that sets it. -/
structure Version (α : Type) where
  /-- L057 (reviewer D5 2026-12-12): a typed day (was `YYYY-MM-DD` text, a malformed one counting from the beginning of
  time) -/
  start : CalDay
  value : α
  source : String := ""
  deriving Repr, Inhabited

/-- A value with its versions (any order). -/
structure Dated (α : Type) where
  versions : List (Version α) := []
  deriving Repr, Inhabited

/-- Versions from `(start, value)` pairs. -/
def versions {α : Type} (xs : List (CalDay × α)) : Dated α := ⟨xs.map fun (s, v) => { start := s, value := v }⟩

/-- Versions from `(start, value, source)` triples. -/
def versionsCited {α : Type} (xs : List (CalDay × α × String)) : Dated α :=
  ⟨xs.map fun (s, v, src) => { start := s, value := v, source := src }⟩

namespace Dated
variable {α : Type}

/-- One version from `start`. -/
def single (start : CalDay) (v : α) (source : String := "") : Dated α := ⟨[{ start, value := v, source }]⟩

/-- The versions that started on or before `date`. -/
def inForce (d : Dated α) (date : String) : List (Version α) :=
  d.versions.filter (fun v => decide (v.start.ord ≤ dateKey date))

/-- The version with the latest start in a list (of equal starts, the later one). -/
def latest : List (Version α) → Option (Version α)
  | [] => none
  | v :: vs =>
    match latest vs with
    | none => some v
    | some w => if v.start.ord ≤ w.start.ord then some w else some v

/-- The version in force on `date`. -/
def version? (d : Dated α) (date : String) : Option (Version α) := latest (d.inForce date)

/-- **The value in force on `date`** (`none` before the first version). -/
def «at» (d : Dated α) (date : String) : Option α := (d.version? date).map (·.value)

/-- The value in force on `date`, or `dflt`. -/
def atD (d : Dated α) (date : String) (dflt : α) : α := (d.at date).getD dflt

/-- The source of the version in force on `date` (`""` when none). -/
def sourceAt (d : Dated α) (date : String) : String := ((d.version? date).map (·.source)).getD ""

/-- Every start is a well-formed date: true by type since D5 (L057); kept for the models' `#guard`s. -/
def wellFormed (d : Dated α) : Bool := d.versions.all fun _ => true
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem inForce_insert_later (l1 l2 : List (Version α)) (v : Version α) (date : String)
    (h : dateKey date < v.start.ord) :
    (⟨l1 ++ v :: l2⟩ : Dated α).inForce date = (⟨l1 ++ l2⟩ : Dated α).inForce date := by
  have hn : ¬ v.start.ord ≤ dateKey date := Nat.not_le.mpr h
  simp [inForce, List.filter_append, hn]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A version dated after `date`, inserted anywhere, never changes the value at `date`.** -/
theorem at_insert_later (l1 l2 : List (Version α)) (v : Version α) (date : String)
    (h : dateKey date < v.start.ord) :
    (⟨l1 ++ v :: l2⟩ : Dated α).at date = (⟨l1 ++ l2⟩ : Dated α).at date := by
  simp only [Dated.at, version?, inForce_insert_later l1 l2 v date h]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Appending a later version (the usual way to add a new year's value). -/
theorem at_append_later (d : Dated α) (v : Version α) (date : String) (h : dateKey date < v.start.ord) :
    (⟨d.versions ++ [v]⟩ : Dated α).at date = d.at date := by
  have := at_insert_later d.versions [] v date h
  simpa using this

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A single version is its value from its start on.** -/
theorem at_single (s : CalDay) (v : α) (src : String) (date : String) (h : s.ord ≤ dateKey date) :
    (single s v src).at date = some v := by
  simp [Dated.at, version?, inForce, single, h, latest]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A single version is constant: the same value on any two dates from its start. -/
theorem at_single_const (s : CalDay) (v : α) (src : String) (d1 d2 : String) (h1 : s.ord ≤ dateKey d1)
    (h2 : s.ord ≤ dateKey d2) : (single s v src).at d1 = (single s v src).at d2 := by
  rw [at_single s v src d1 h1, at_single s v src d2 h2]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Before its start a single version gives nothing (no value is guessed). -/
theorem at_single_before (s : CalDay) (v : α) (src : String) (date : String) (h : dateKey date < s.ord) :
    (single s v src).at date = none := by
  have hn : ¬ s.ord ≤ dateKey date := Nat.not_le.mpr h
  simp [Dated.at, version?, inForce, single, hn, latest]

end Dated

/-- The event date of a line (its `"date"`, else 1 July of its tax year). -/
def eventDate (g : CanonGlobal) : String := (lineWhen none g).date

/-- A family chosen by the line's event date among dated versions; none in force: no charge, and the family's name is
listed by `Family.datedUnknown`. -/
def Family.dated (name : String) (covers : List Oecd) (fs : Dated Family) : Family :=
  { name, covers, run := fun args g prev => match fs.at (eventDate g) with
      | some f => f.run args g prev
      | none => [] }

/-- The grade-C line of a dated family with no version in force on the line's event date. -/
def Family.datedUnknown (name : String) (fs : Dated Family) (g : CanonGlobal) : List String :=
  if (fs.at (eventDate g)).isSome then [] else [s!"{name}: no version in force on {eventDate g} (grade C)"]

end TaxKernel.Global
