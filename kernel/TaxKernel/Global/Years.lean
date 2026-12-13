import TaxKernel.Global.Master
import TaxKernel.Keys

/-!
# TaxKernel.Global.Years (2.10.0, 2026-11-22): which year's law answers a line

Until 2.9.0 every country model encoded tax year 2025 (the year holding most of 2025) and answered every line with it,
whatever the line's `"year"` or `"date"`: a 2026 line silently got 2025 rules. From 2.10.0 the exe's `--global` mode
(`Run.globalLine`, used by every model through `globalMain`) dispatches each line by its dates (y2026/PLAN.md):

* **tax year** of the annual taxes (PIT, CIT, contributions, payroll, property, wealth, vehicle): the line's `"year"`;
  when the line gives no `"year"` but a `"date"`, the date's year; else the household's year (default 2025);
* **event date** of the event taxes (VAT and sales taxes, excises, customs and other taxes on goods, transfer and stamp
  duties, inheritance and gift, disposals): the line's `"date"` (`YYYY-MM-DD`), else 1 July of the tax year;
* `--date D` (exe option, removed before the PIT model sees the options) answers the line as of `D`: tax year = `D`'s
  year, event date = `D`, and `"year"`/`"date"` are written into the line for the families that read them.

A model answers the years it has (`YearModels`; a plain 2.0-2.9 `GlobalModel` has 2025 only: `singleYear`). **A part of
a line no model of its year covers is never computed with another year's rules**: its taxes are listed in `unsupported`
as `"<oecd> <tax>: <year> not modelled (grade C)"` (named from the 2025 model, nothing of it booked), its headings drop
out of `covered`, the 1.x `pit` line is `null` when the tax year is not modelled.

**2025 lines are untouched** (`yearsLine_2025`, `globalLine_2025`): a line whose tax year and event date are in 2025,
read without `--date`, gives exactly the 2.9.0 output (`globalLineV29`), byte for byte. Other lines gain the fields
`taxYear`, `eventDate`, `rulesOf` (and `lawDate` with `--date`).
-/

namespace TaxKernel.Global
open Lean TaxKernel

/-- The year of an ISO date: its first four characters when they are digits. -/
def dateYear? (s : String) : Option Nat :=
  let y := (s.take 4).toString
  if y.length == 4 && y.all Char.isDigit then y.toNat? else none

/-- `"YYYY-MM-DD"` as the number `YYYYMMDD` (month 1-12, day 1-31); `none` when malformed. -/
def dateKey? (s : String) : Option Nat :=
  match s.splitOn "-" with
  | [y, m, d] =>
    if y.length == 4 && m.length == 2 && d.length == 2 && y.all Char.isDigit && m.all Char.isDigit
        && d.all Char.isDigit then
      let yy := y.toNat!; let mm := m.toNat!; let dd := d.toNat!
      if 1 ≤ mm && mm ≤ 12 && 1 ≤ dd && dd ≤ 31 then some (yy * 10000 + mm * 100 + dd) else none
    else none
  | _ => none

/-- `dateKey?` with 0 for a malformed date (before every date). -/
def dateKey (s : String) : Nat := (dateKey? s).getD 0

/-- Headings taxed by the event date (PLAN Y2026): inheritance and gift, financial and capital transactions, VAT, sales
taxes, excises, other taxes on goods (customs). -/
def Oecd.byEvent : Oecd → Bool
  | .estate | .transactions | .vat | .salesTax | .excise | .goodsOther => true
  | _ => false

/-- A charge taxed by the event date: an event heading, or a disposal charge (typed flag `Charge.onDisposal`, L057
reviewer D20; it was the event text "disposal …"). -/
def Charge.byEvent (c : Charge) : Bool := c.oecd.byEvent || c.onDisposal

/-- When a line is answered: tax year of the annual taxes, event date of the event taxes, the `--date` given.
L012 (reviewer D4 2026-12-12): the fields are any `Nat` / `String`, but every `LineWhen` the loops build comes from
`lineWhen` on a guarded line: `date` is then `--date` or the line's `"date"` (both `YYYY-MM-DD`, checked by `LineGuard`,
a malformed one is answered by an error line), or, with neither, the middle of the tax year (`lineWhen_default`); and a
`year` no dated model answers computes nothing (every heading `"notModelled"`). -/
structure LineWhen where
  year : Nat
  date : String
  lawDate : Option String := none
  deriving Repr, Inhabited, BEq

/-- The year whose law answers the event taxes. -/
def LineWhen.eventYear (w : LineWhen) : Nat := (dateYear? w.date).getD w.year

/-- The 2.9.0 reading: tax year 2025, event date in 2025, no `--date`. -/
def LineWhen.is2025 (w : LineWhen) : Bool := w.lawDate.isNone && w.year == 2025 && w.eventYear == 2025

/-- The line's top-level `"date"` when its year can be read. -/
def lineDate? (g : CanonGlobal) : Option String :=
  match g.str? "date" with
  | some d => if (dateYear? d).isSome then some d else none
  | none => none

/-- The tax year and event date of a line (module doc). -/
def lineWhen (lawDate : Option String) (g : CanonGlobal) : LineWhen :=
  match lawDate with
  | some d => { year := (dateYear? d).getD g.year, date := d, lawDate := some d }
  | none =>
    let hasYear := match g.raw.getObjVal? TaxKernel.K.«year».name with | .ok _ => true | .error _ => false
    match lineDate? g with
    | some d => { year := if hasYear then g.year else (dateYear? d).getD g.year, date := d }
    | none => { year := g.year, date := s!"{g.year}-07-01" }

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L012: with no `--date` and no readable line date, the event date is 1 July of the tax year, so the event year is the
tax year. -/
theorem lineWhen_default (g : CanonGlobal) (h : lineDate? g = none) :
    lineWhen none g = { year := g.year, date := s!"{g.year}-07-01" } := by
  simp [lineWhen, h]

/-- The entity as answered for `w`: its year (also in the household and its input line, for models that re-read the
line), and with `--date` the line's `"year"` and `"date"`. Used only off the 2025 path. -/
def LineWhen.apply (w : LineWhen) (g : CanonGlobal) : CanonGlobal :=
  let setY (j : Json) : Json := match j with
    | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson w.year)
    | _ => j
  let raw := match w.lawDate with
    | some d => match g.raw with
      | .obj _ => (setY g.raw).setObjVal! TaxKernel.K.«date».name (Json.str d)
      | _ => g.raw
    | none => g.raw
  { g with year := w.year, raw, household := { g.household with year := w.year, raw := setY g.household.raw } }

/-- 2.13.0: the reading of a line for its **event** taxes: the year is the calendar year of the event date (`eventYear`).
Event families (DatedVat periods, ExciseRule and Customs windows, GoodsValue, vehicle ages) read their dates within
`g.year`, so an event model run with another year (a fiscal key's annual year, or a line's `"year"`) clamps every date
to the start or the end of that year (KERNEL 2.13.0 event-date fix). -/
def LineWhen.eventWhen (w : LineWhen) : LineWhen := { w with year := w.eventYear }

/-- 2.13.0: the entity as answered for its event taxes: `w.apply` with the event date's calendar year. -/
def LineWhen.applyEvent (w : LineWhen) (g : CanonGlobal) : CanonGlobal := w.eventWhen.apply g

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **The event entity's year is the event date's calendar year.** -/
theorem LineWhen.applyEvent_year (w : LineWhen) (g : CanonGlobal) : (w.applyEvent g).year = w.eventYear := by
  simp only [LineWhen.applyEvent, LineWhen.eventWhen, LineWhen.apply]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- ... and so is its household's year. -/
theorem LineWhen.applyEvent_household_year (w : LineWhen) (g : CanonGlobal) :
    (w.applyEvent g).household.year = w.eventYear := by
  simp only [LineWhen.applyEvent, LineWhen.eventWhen, LineWhen.apply]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- With the tax year equal to the event year, the event entity is the entity of `w`. -/
theorem LineWhen.applyEvent_same (w : LineWhen) (g : CanonGlobal) (h : w.year = w.eventYear) :
    w.applyEvent g = w.apply g := by
  cases w with
  | mk y d l =>
    simp only [LineWhen.eventYear] at h
    simp only [LineWhen.applyEvent, LineWhen.eventWhen, LineWhen.eventYear, ← h]

/-- The model of each tax year a country answers for (`none`: not modelled). -/
abbrev YearModels := Nat → Option GlobalModel

/-- A 2.0-2.9 model: tax year 2025 only. -/
def singleYear (m : GlobalModel) : YearModels := fun y => if y == 2025 then some m else none
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem singleYear_2025 (m : GlobalModel) : singleYear m 2025 = some m := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem singleYear_other (m : GlobalModel) (y : Nat) (h : y ≠ 2025) : singleYear m y = none := by
  simp [singleYear, h]

/-- The `unsupported` entry of a tax a year does not model (the scorer's grade-C form). -/
def notModelledLine (c : Charge) (y : Nat) : String := s!"{c.oecd.code} {c.tax}: {y} not modelled (grade C)"

/-- The taxes (annual or event) the 2025 model would charge, each once, as not modelled in year `y`. Only their names
are read: nothing the 2025 model computes is booked. -/
def missingTaxes (base : GlobalModel) (args : List String) (g : CanonGlobal) (y : Nat) (event : Bool) : List String :=
  (((base.computeGlobal args g).charges.filter (fun c => c.byEvent == event)).map (notModelledLine · y)).eraseDups

/-- The output for a line off the 2025 path: annual taxes from the model of the tax year, event taxes from the model of
the event date's year; every part without a model is listed as grade C. -/
def datedOut (base : GlobalModel) (ms : YearModels) (args : List String) (g : CanonGlobal) (w : LineWhen) : OutGlobal :=
  let ya := w.year
  let ye := w.eventYear
  let oa := (ms ya).map (·.computeGlobal args g)
  let none0 : OutGlobal :=
    { id := g.id, country := base.code, currency := base.currency, pit := Json.null, charges := [], benefits := 0,
      covered := [], absent := [], notes := [], unsupported := [], gross := g.grossResources,
      assumed := base.inputNotes g }
  if ye == ya then
    match oa with
    | some o => o
    | none => { none0 with unsupported := missingTaxes base args g ya false ++ missingTaxes base args g ya true }
  else
    let oe := (ms ye).map (·.computeGlobal args (w.applyEvent g))  -- 2.13.0: event year
    let part (o : Option OutGlobal) (ev : Bool) : List Charge :=
      match o with | some o => o.charges.filter (·.byEvent == ev) | none => []
    let cov (o : Option OutGlobal) (ev : Bool) : List Oecd :=
      match o with | some o => o.covered.filter (·.byEvent == ev) | none => []
    let uns (o : Option OutGlobal) : List String := match o with | some o => o.unsupported | none => []
    let nts (o : Option OutGlobal) : List String := match o with | some o => o.notes | none => []
    let asm (o : Option OutGlobal) : List String := match o with | some o => o.assumed | none => base.inputNotes g
    { none0 with
      assumed := (asm oa ++ asm oe).eraseDups,
      pit := match oa with | some o => o.pit | none => Json.null,
      charges := part oa false ++ part oe true,
      benefits := match oa with | some o => o.benefits | none => 0,
      covered := cov oa false ++ cov oe true,
      absent := match oa with | some o => o.absent | none => (match oe with | some o => o.absent | none => []),
      notes := (nts oa ++ nts oe).eraseDups,
      unsupported := (uns oa ++ uns oe).eraseDups
        ++ (if oa.isSome then [] else missingTaxes base args g ya false)
        ++ (if oe.isSome then [] else missingTaxes base args g ye true) }

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Nothing is computed for a line no model of its years covers**: no charge, no PIT line. -/
theorem datedOut_unmodelled (base : GlobalModel) (ms : YearModels) (args : List String) (g : CanonGlobal)
    (w : LineWhen) (ha : ms w.year = none) (he : ms w.eventYear = none) :
    (datedOut base ms args g w).charges = [] ∧ (datedOut base ms args g w).pit = Json.null := by
  unfold datedOut
  simp only [ha, he, Option.map_none]
  split <;> simp_all

/-- The output line off the 2025 path: the 2.0 output and `taxYear`, `eventDate`, `rulesOf` (`lawDate` with `--date`). -/
def datedJson (o : OutGlobal) (w : LineWhen) (ms : YearModels) : Json :=
  let st (y : Nat) : Json := Json.str (if (ms y).isSome then toString y else "not modelled")
  let j := o.toJson
  let j := j.setObjVal! TaxKernel.K.«taxYear».name (toJson w.year)
  let j := j.setObjVal! TaxKernel.K.«eventDate».name (Json.str w.date)
  let j := j.setObjVal! TaxKernel.K.«rulesOf».name (Json.mkObj [("annual", st w.year), ("event", st w.eventYear)])
  match w.lawDate with
  | some d => j.setObjVal! TaxKernel.K.«lawDate».name (Json.str d)
  | none => j

/-- One input line read as a global entity and answered by `f`; the error lines of 2.0. -/
def gLine (f : CanonGlobal → String) (line : String) : String :=
  match Json.parse line with
  | .error e => errorLine "" s!"bad JSON: {e}"
  | .ok j =>
    match parseGlobal j with
    | .error e =>
      let id := match j.getObjVal? TaxKernel.K.«id».name with | .ok (.str s) => s | _ => ""
      errorLine id e
    | .ok g => f g

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Two answers that agree on every entity the line can be read as give the same line. -/
theorem gLine_congr (f f' : CanonGlobal → String) (line : String)
    (h : ∀ j g, Json.parse line = .ok j → parseGlobal j = .ok g → f g = f' g) : gLine f line = gLine f' line := by
  revert h
  unfold gLine
  generalize Json.parse line = r
  intro h
  cases r with
  | error e => rfl
  | ok j =>
    have h' : ∀ g, parseGlobal j = .ok g → f g = f' g := fun g hg => h j g rfl hg
    dsimp only
    revert h'
    generalize parseGlobal j = q
    intro h'
    cases q with
    | error e => rfl
    | ok g => exact h' g rfl

/-- The 2.9.0 `globalLine`, verbatim (the 2025 path of the dispatcher). -/
def globalLineV29 (m : GlobalModel) (args : List String) (line : String) : String :=
  gLine (fun g => Json.compress (m.computeGlobal args g).toJson) line

/-- **The dispatcher**: one input line, answered by the model of its years (module doc). -/
def yearsLine (base : GlobalModel) (ms : YearModels) (args : List String) (lawDate : Option String)
    (line : String) : String :=
  gLine (fun g =>
    let w := lineWhen lawDate g
    if w.is2025 then
      match ms 2025 with
      | some m => Json.compress (m.computeGlobal args g).toJson
      | none => Json.compress (datedJson (datedOut base ms args (w.apply g) w) w ms)
    else Json.compress (datedJson (datedOut base ms args (w.apply g) w) w ms)) line

/-- A line read as 2025 (tax year and event date in 2025, no `--date`). Error lines count as 2025 (they are answered as
before). -/
def Line2025 (line : String) : Prop :=
  ∀ j g, Json.parse line = .ok j → parseGlobal j = .ok g → (lineWhen none g).is2025 = true

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **For a 2025 line the dispatcher is the 2025 model, byte for byte** (whatever the other years hold). -/
theorem yearsLine_2025 (base m : GlobalModel) (ms : YearModels) (args : List String) (line : String)
    (h : ms 2025 = some m) (h25 : Line2025 line) :
    yearsLine base ms args none line = globalLineV29 m args line := by
  unfold yearsLine globalLineV29
  apply gLine_congr
  intro j g hp hg
  simp [h25 j g hp hg, h]

/-- The exe's `--global` line function from 2.10.0: the dispatcher over the single 2025 model. -/
def globalLine (m : GlobalModel) (args : List String) (line : String) : String :=
  yearsLine m (singleYear m) args none line

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Every 2.0-2.9 model answers a 2025 line exactly as in 2.9.0.** -/
theorem globalLine_2025 (m : GlobalModel) (args : List String) (line : String) (h25 : Line2025 line) :
    globalLine m args line = globalLineV29 m args line :=
  yearsLine_2025 m m (singleYear m) args line rfl h25

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A line of another year never gets 2025 rules from a single-year model: no charge and no PIT line when neither its
tax year nor its event date is in 2025. -/
theorem singleYear_unmodelled (m : GlobalModel) (args : List String) (g : CanonGlobal) (w : LineWhen)
    (ha : w.year ≠ 2025) (he : w.eventYear ≠ 2025) :
    (datedOut m (singleYear m) args g w).charges = [] ∧ (datedOut m (singleYear m) args g w).pit = Json.null :=
  datedOut_unmodelled m _ args g w (singleYear_other m _ ha) (singleYear_other m _ he)

end TaxKernel.Global
