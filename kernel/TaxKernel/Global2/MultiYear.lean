import TaxKernel.Global2.Dated

/-!
# TaxKernel.Global2.MultiYear (2.10.0, 2026-11-22): a country model that answers several tax years

The 2025 model stays exactly as released (`DatedModel.base`); each further tax year is a `GlobalModel` built from it
with `GlobalModel.forYear` and a `YearPlan` that says, **family by family** (by `Family.name`), what the year's law is:

| `FamilyYear` | meaning | output |
|---|---|---|
| `.same evidence` | the provision as in force in the year was read and is unchanged | the 2025 code, every charge's `statute` + `"; 2026: <evidence>"` |
| `.replace fs` | changed: the family rewritten for the year | `fs` |
| `.repealed evidence` | no longer levied | no charge; a note naming the taxes |
| `.unknown` (default) | not read for the year ("no news is not evidence") | no charge; each tax the 2025 code would charge listed as `"<oecd> <tax>: <year> not modelled (grade C)"` |

and for the 1.x PIT (`PitYear`): `.same evidence` (the 1.x model, it reads the year itself or nothing changed),
`.line pit evidence` (the year's PIT line function: `ofCountry` models give `fun args c => (k26.computeWith args c).toJson`,
`ofLine` models the line function of their `Y2026` copy), or `.unknown` (`pit` null, PIT taxes grade C). New taxes of
the year go in `extra` (appended after the 2025 families).

    def dated : DatedModel := { base := model, years := [model.forYear plan2026] }
    def main (args : List String) : IO UInt32 := TaxKernel.Global.datedMain legacyMain PlGlobal.dated args

`datedMain` is `globalMain` with the model's years: without `--global` the 1.x exe (`datedMain_legacy`); with it each
line goes to the model of its tax year (annual taxes) and of its event date (event taxes), `Global.Years`. **For every
2025 line the output is the 2025 model's, byte for byte** (`DatedModel.line_2025`).

Caution: a family built by `withStack` (or any family that captured `pit`) prices income on the 2025 PIT; give it
`.replace` with the family of `(m26.withStack rules)` or `.unknown`, never `.same`.
-/

namespace TaxKernel.Global
open Lean TaxKernel

/-- A charge reused unchanged in another year cites that year's evidence. -/
def Charge.citeYear (c : Charge) (y : Nat) (evidence : String) : Charge :=
  { c with statute := c.statute ++ s!"; {y}: {evidence}" }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem Charge.citeYear_due (c : Charge) (y : Nat) (e : String) : (c.citeYear y e).due = c.due := rfl
theorem Charge.citeYear_wf (c : Charge) (y : Nat) (e : String) (h : c.WF) : (c.citeYear y e).WF := h

/-! ### 2.13.3: a year's citation never hides a withholding placeholder

`Charge.citeYear` (a `.same` family) and a family that appends the year's evidence to every statute (y2026 mkmodel's
`filter`, builders' replacements) turned the placeholder statute `noWhtRule` into `"no withholding rule; 2026: …"`.
`Charge.unreadWht` then no longer saw it: a year's model booked a 0 charge per payment abroad that no rule matches and
listed none of them grade C, where the 2025 path drops them and lists the payments (R-FT2-1, 2.3.0). Every family of a
year's model (`forYear`: reused, replaced and new) now gives such a charge its placeholder statute back
(`Charge.unciteWht`), so `computeGlobal` treats it exactly as on the 2025 path. The 2025 model (`DatedModel.base`) is not
touched. -/

def kernelVersionWht : String := "TaxKernel 2.13.3 (2026-11-22)"

/-- A withholding placeholder whose statute a year's citation extended: bearer withheld, due 0, statute
`noWhtRule ++ "; …"`. -/
def Charge.yearPlaceholder (c : Charge) : Bool :=
  c.bearer == .withheld && c.due == 0 && c.isId noWhtRuleId

/-- Such a charge with the placeholder statute back; every other charge as it is. -/
def Charge.unciteWht (c : Charge) : Charge :=
  if c.yearPlaceholder then { c with statute := noWhtRule } else c

/-- A family whose cited placeholders are placeholders again. -/
def Family.unciteWht (f : Family) : Family :=
  { f with run := fun args g prev => (f.run args g prev).map Charge.unciteWht }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem Charge.unciteWht_due (c : Charge) : c.unciteWht.due = c.due := by
  unfold Charge.unciteWht; split <;> rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem Charge.unciteWht_event (c : Charge) : c.unciteWht.event = c.event := by
  unfold Charge.unciteWht; split <;> rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem Charge.unciteWht_other (c : Charge) (h : c.yearPlaceholder = false) : c.unciteWht = c := by
  simp [Charge.unciteWht, h]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A cited placeholder is a placeholder again**: `WhtRead.kept` drops it and `WhtRead.unread` lists its payment. -/
theorem Charge.unciteWht_unreadWht (c : Charge) (h : c.yearPlaceholder = true) : c.unciteWht.unreadWht = true := by
  have h' := h
  simp only [Charge.yearPlaceholder, Bool.and_eq_true] at h'
  simp only [Charge.unciteWht, h, ↓reduceIte, Charge.unreadWht, Bool.and_eq_true]
  exact ⟨⟨h'.1.1, h'.2⟩, h'.1.2⟩

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Restoring placeholders never changes an amount. -/
theorem Family.unciteWht_due (f : Family) (args : List String) (g : CanonGlobal) (prev : List Charge) :
    (f.unciteWht.run args g prev).map (·.due) = (f.run args g prev).map (·.due) := by
  show ((f.run args g prev).map Charge.unciteWht).map (·.due) = (f.run args g prev).map (·.due)
  simp [Function.comp_def, Charge.unciteWht_due]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Every cited placeholder of a year's family reaches `WhtRead` as a placeholder**, with its event and a due of 0. -/
theorem Family.unciteWht_placeholder (f : Family) (args : List String) (g : CanonGlobal) (prev : List Charge)
    (c : Charge) (hc : c ∈ f.run args g prev) (h : c.yearPlaceholder = true) :
    ∃ c' ∈ f.unciteWht.run args g prev, c'.unreadWht = true ∧ c'.event = c.event ∧ c'.due = 0 := by
  have h' := h
  simp only [Charge.yearPlaceholder, Bool.and_eq_true, beq_iff_eq] at h'
  refine ⟨c.unciteWht, ?_, Charge.unciteWht_unreadWht c h, Charge.unciteWht_event c, ?_⟩
  · show c.unciteWht ∈ (f.run args g prev).map Charge.unciteWht
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · rw [Charge.unciteWht_due]; exact h'.1.2

/-- What a 2025 family is in another tax year. -/
inductive FamilyYear where
  | same (evidence : String)
  | replace (fs : List Family)
  | repealed (evidence : String)
  | unknown
  /-- L057 (reviewer D12 2026-12-12): the 2025 family rewritten for the year **from itself**: `forYear` hands the plan the
  family the arm is keyed to (`YearPlan.familiesOf`), so the plan never looks that family up again by its name. Replaces
  the generated `.replace ((m.families.filter (·.name == n)).map g)`, the same list `[g f]` whenever one family of `m`
  bears the name (`FamilyYear.rework_eq_replace`; each converted plan `#guard`s that its reworked names are unique). -/
  | rework (g : Family → Family)

/-- What the 1.x PIT is in another tax year. -/
inductive PitYear where
  | same (evidence : String)
  | line (pit : List String → HouseholdLine → Json) (evidence : String)
  | unknown

/-- A tax year's plan for a 2025 model. `families` is keyed by the 2025 family's `name` (L058, reviewer D4 2026-12-12: the
key is the `Family` identifier of the 200 models, not a typed one); a name the plan does not match, misspelt included,
reads as `.unknown`, which is not silent: every tax the family would charge is listed `"…: <year> not modelled
(grade C)"` (`forYear_unknown_listed`). `year` (L012) is the dispatch key of the plan: the year's model answers exactly the lines of that
year (`GlobalModel.forYear_year`, `DatedModel.forLine`). -/
structure YearPlan where
  year : Nat
  pit : PitYear := .unknown
  /-- by the 2025 family's `name`; default: not read (grade C) -/
  families : String → FamilyYear := fun _ => .unknown
  /-- new taxes of the year (after the 2025 families) -/
  extra : List Family := []
  /-- headings not levied in the year, each with the year's provision (2025's citations are not carried over) -/
  absent : List Absent := []
  notes : List String := []
  /-- keep the 2025 model's `unsupported` entries (modelling limits of the reused code) -/
  keepUnsupported : Bool := true
  unsupported : List String → CanonGlobal → List String := fun _ _ => []

/-- A family reused unchanged: the same charges, each citing the year's evidence. -/
def Family.reuse (f : Family) (y : Nat) (evidence : String) : Family :=
  { f with run := fun args g prev => (f.run args g prev).map (·.citeYear y evidence) }

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Reusing a family never changes an amount.** -/
theorem Family.reuse_due (f : Family) (y : Nat) (e : String) (args : List String) (g : CanonGlobal)
    (prev : List Charge) : ((f.reuse y e).run args g prev).map (·.due) = (f.run args g prev).map (·.due) := by
  simp [Family.reuse, Function.comp_def, Charge.citeYear_due]

def YearPlan.familiesOf (p : YearPlan) (f : Family) : List Family :=
  match p.families f.name with
  | .same ev => [f.reuse p.year ev]
  | .replace fs => fs
  | .repealed _ => []
  | .unknown => []
  | .rework g => [g f]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D12): a reworked family is the plan's rewrite of exactly the family it is keyed to. -/
theorem YearPlan.familiesOf_rework (p : YearPlan) (f : Family) (g : Family → Family)
    (h : p.families f.name = .rework g) : p.familiesOf f = [g f] := by
  simp [YearPlan.familiesOf, h]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D12): `.rework g` is the generated `.replace ((m.families.filter (·.name == f.name)).map g)` whenever
`f` is the one family of `m` with its name. -/
theorem FamilyYear.rework_eq_replace (fs : List Family) (f : Family) (g : Family → Family)
    (h : fs.filter (·.name == f.name) = [f]) : (fs.filter (·.name == f.name)).map g = [g f] := by
  simp [h]

def YearPlan.isUnknown (p : YearPlan) (f : Family) : Bool :=
  match p.families f.name with | .unknown => true | _ => false

def YearPlan.repealNote (p : YearPlan) (f : Family) : List String :=
  match p.families f.name with
  | .repealed ev => [s!"{f.name}: repealed for {p.year} ({ev})"]
  | _ => []

/-- The 2025 model's PIT taxes for the entity (names only, for the grade-C list). -/
def GlobalModel.pitTaxes (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  m.pitChargesFor g (m.pit args (m.route g))

/-- **The model of another tax year** (module doc). -/
def GlobalModel.forYear (m : GlobalModel) (p : YearPlan) : GlobalModel :=
  { m with
    year := p.year,
    pit := match p.pit with
      | .same _ => m.pit
      | .line f _ => f
      | .unknown => fun _ _ => Json.null,
    pitCharges := match p.pit with
      | .same ev => fun j => (m.pitCharges j).map (·.citeYear p.year ev)
      | .line _ ev => fun j => (m.pitCharges j).map (·.citeYear p.year ev)
      | .unknown => fun _ => [],
    families := (m.families.flatMap p.familiesOf ++ p.extra).map Family.unciteWht,
    absent := p.absent,
    notes := p.notes ++ m.families.flatMap p.repealNote,
    unsupported := fun args g =>
      (if p.keepUnsupported then m.unsupported args g else [])
      ++ p.unsupported args g
      ++ (match p.pit with
          | .unknown => ((m.pitTaxes args g).map (notModelledLine · p.year)).eraseDups
          | _ => [])
      ++ (((m.families.filter p.isUnknown).flatMap (fun f => (f.run args g []).map (notModelledLine · p.year))).eraseDups) }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem GlobalModel.forYear_year (m : GlobalModel) (p : YearPlan) : (m.forYear p).year = p.year := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L058 (reviewer D4 2026-12-12): a 2025 family the plan does not match by name (`.unknown`) charges nothing in the year
and each tax it would charge is listed as not modelled in the year's `unsupported`. -/
theorem forYear_unknown_listed (m : GlobalModel) (p : YearPlan) (f : Family) (args : List String) (g : CanonGlobal)
    (hf : f ∈ m.families) (hu : p.isUnknown f = true) (c : Charge) (hc : c ∈ f.run args g []) :
    p.familiesOf f = [] ∧ notModelledLine c p.year ∈ (m.forYear p).unsupported args g := by
  constructor
  · unfold YearPlan.familiesOf; unfold YearPlan.isUnknown at hu; split at hu <;> simp_all
  · simp only [GlobalModel.forYear, List.mem_append]
    right
    rw [List.mem_eraseDups]
    exact List.mem_flatMap.mpr ⟨f, List.mem_filter.mpr ⟨hf, hu⟩, List.mem_map.mpr ⟨c, hc, rfl⟩⟩

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- 2.13.3: a year's families are the plan's families with their cited placeholders restored. -/
theorem GlobalModel.forYear_families (m : GlobalModel) (p : YearPlan) :
    (m.forYear p).families = (m.families.flatMap p.familiesOf ++ p.extra).map Family.unciteWht := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- With the PIT unchanged for the year, the year's model prints the 1.x line of the 2025 model. -/
theorem GlobalModel.forYear_pit_same (m : GlobalModel) (p : YearPlan) (ev : String) (h : p.pit = .same ev) :
    (m.forYear p).pit = m.pit := by
  simp [GlobalModel.forYear, h]

/-- A country model with its tax years. -/
structure DatedModel where
  /-- the 2025 model, exactly as released -/
  base : GlobalModel
  /-- the models of further tax years (`year` = the year as a number: `forYear` sets it) -/
  years : List GlobalModel := []

def DatedModel.forYear (dm : DatedModel) : YearModels := fun y =>
  if y == 2025 then some dm.base else dm.years.find? (fun m => m.year == y)
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem DatedModel.forYear_2025 (dm : DatedModel) : dm.forYear 2025 = some dm.base := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **For every 2025 line the dated model's output is the 2025 model's, byte for byte.** -/
theorem DatedModel.line_2025 (dm : DatedModel) (args : List String) (line : String) (h25 : Line2025 line) :
    yearsLine dm.base dm.forYear args none line = globalLineV29 dm.base args line :=
  yearsLine_2025 dm.base dm.base dm.forYear args line rfl h25

/-- The exe's `main` for a dated model: the 1.x `main` without `--global`. -/
def datedMain (legacy : List String → IO UInt32) (dm : DatedModel) (args : List String) : IO UInt32 :=
  if args.contains "--global" then yearsRun dm.base dm.forYear args else legacy args
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem datedMain_legacy (legacy : List String → IO UInt32) (dm : DatedModel) (args : List String)
    (h : args.contains "--global" = false) : datedMain legacy dm args = legacy args := by
  unfold datedMain; rw [h]; rfl

end TaxKernel.Global
