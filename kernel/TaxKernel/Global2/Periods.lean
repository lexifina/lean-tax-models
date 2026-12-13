import TaxKernel.Global2.MultiYear
import TaxKernel.Keys

/-!
# TaxKernel.Global2.Periods (2.11.0, 2026-11-22): a year key answers the dates it covers

Until 2.10.0 a dated line went to the year key of its **calendar** year. For a country whose tax year is not the
calendar year a key covers a fiscal period (IN key 2025 = FY 2025-26, 1.4.2025-31.3.2026), so a date in a gap (IN
2025-02-01, FY 2024-25) was answered with the wrong year's rules. From 2.11.0 a model may give each key its **period**
(`KeyPeriod`, dates as `YYYYMMDD`, both ends included): the tax year of its annual taxes and the event-date window of its
event taxes (default: the key's calendar year). A model with periods runs `periodMain` (`periodsLine`):

* **annual taxes**: `--date D` selects the key whose annual period contains `D`; else the line's `"year"` is the key of
  that label (the country's convention: IN `"year": 2025` = FY 2025-26, exactly as in 2.10); else the line's `"date"`
  selects by period; else the household's year (default 2025);
* **event taxes**: the event date (`--date`, else the line's `"date"`) selects the key whose event period contains it; an
  undated line uses its year's key, as in 2.10;
* several periods contain the date: the latest-starting one (`latestStart`); **none** contains it and the date's calendar
  year is a key with a period: no key (a gap). Then nothing of that part is computed and each of its taxes is listed as
  `"<oecd> <tax>: <date> not modelled (grade C)"` (`datedOutK_gap`).

Guarantees (no `sorry`): with no periods the dispatch is 2.10's, byte for byte (`periodsLine_nil`); an undated line
(no `"date"`, no `--date`: every `"year": 2025` line of the checks) is 2.10's whatever the periods (`periodsLine_undated`);
every line whose keys are the 2.10 years is 2.10's (`periodsLine_agree`); a date in exactly one period selects that key
(`Periods.keyAt_unique`); a date in no period of a key-year books no charge and no PIT line (`Periods.keyAt_gap`,
`datedOutK_gap`). Calendar-year models keep `datedMain` / `globalMain` (the 2.10 code, unchanged).
-/

namespace TaxKernel.Global
open Lean TaxKernel

/-- The dates a year key covers, as `YYYYMMDD`, both ends included: the tax year of its annual taxes and the window of
event dates its event taxes answer (default: the key's calendar year). -/
structure KeyPeriod where
  key : Nat
  annualFrom : Nat
  annualTo : Nat
  eventFrom : Nat := key * 10000 + 101
  eventTo : Nat := key * 10000 + 1231
  deriving Repr, Inhabited, BEq

/-- A model's key periods (keys not listed cover their calendar year). -/
abbrev Periods := List KeyPeriod

/-- The annual (`true`) or event (`false`) period of a key. -/
def KeyPeriod.span (p : KeyPeriod) (annual : Bool) : Nat × Nat :=
  if annual then (p.annualFrom, p.annualTo) else (p.eventFrom, p.eventTo)

/-- The period contains the date (`YYYYMMDD`). -/
def KeyPeriod.holds (p : KeyPeriod) (annual : Bool) (d : Nat) : Bool :=
  (p.span annual).1 ≤ d && d ≤ (p.span annual).2

/-- The latest-starting period (the first on ties). -/
def latestStart (annual : Bool) : List KeyPeriod → Option KeyPeriod
  | [] => none
  | p :: ps =>
    match latestStart annual ps with
    | none => some p
    | some q => if (p.span annual).1 < (q.span annual).1 then some q else some p

/-- The key answering the date `n` (`YYYYMMDD`; `y` = its year): the latest-starting listed period containing it; when
none does, the calendar year `y` unless `y` is a listed key (then `none`: a gap). -/
def Periods.keyAtN (ps : Periods) (annual : Bool) (n : Nat) (y : Nat) : Option Nat :=
  match latestStart annual (ps.filter (·.holds annual n)) with
  | some p => some p.key
  | none => if ps.any (·.key == y) then none else some y

/-- **The key answering a date** `d` (`YYYY-MM-DD`; `y` = its year as 2.10 reads it): `keyAtN`; a malformed date (whose
year 2.10 reads) keeps the calendar year `y`, as in 2.10. -/
def Periods.keyAt (ps : Periods) (annual : Bool) (d : String) (y : Nat) : Option Nat :=
  match dateKey? d with
  | some n => ps.keyAtN annual n y
  | none => some y

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **No periods: the calendar year**, as 2.10. -/
theorem Periods.keyAt_nil (annual : Bool) (d : String) (y : Nat) : Periods.keyAt [] annual d y = some y := by
  unfold Periods.keyAt
  split <;> rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A date inside exactly one period selects that key.** -/
theorem Periods.keyAt_unique (ps : Periods) (annual : Bool) (d : String) (n y : Nat) (p : KeyPeriod)
    (hd : dateKey? d = some n) (h : ps.filter (·.holds annual n) = [p]) : ps.keyAt annual d y = some p.key := by
  simp [Periods.keyAt, hd, Periods.keyAtN, h, latestStart]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A date inside no period, in the calendar year of a listed key: no key.** -/
theorem Periods.keyAt_gap (ps : Periods) (annual : Bool) (d : String) (n y : Nat) (hd : dateKey? d = some n)
    (h : ps.filter (·.holds annual n) = []) (hy : ps.any (·.key == y) = true) :
    ps.keyAt annual d y = none := by
  simp only [Periods.keyAt, hd, Periods.keyAtN, h, latestStart, hy, ite_true]

/-- The line gives a top-level `"year"`. -/
def hasYearField (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? TaxKernel.K.«year».name with | .ok _ => true | .error _ => false

/-- The date that selects the annual key: `--date`, else the line's `"date"` when it gives no `"year"`. -/
def annualDate? (lawDate : Option String) (g : CanonGlobal) : Option String :=
  match lawDate with
  | some d => some d
  | none => if hasYearField g then none else lineDate? g

/-- The date that selects the event key: `--date`, else the line's `"date"`. -/
def eventDate? (lawDate : Option String) (g : CanonGlobal) : Option String :=
  match lawDate with
  | some d => some d
  | none => lineDate? g

/-- A key chosen by a date when there is one, else the year `y` itself. -/
def Periods.keyBy (ps : Periods) (annual : Bool) (d? : Option String) (y : Nat) : Option Nat :=
  match d? with
  | some d => ps.keyAt annual d y
  | none => some y
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem Periods.keyBy_none (ps : Periods) (annual : Bool) (y : Nat) : ps.keyBy annual none y = some y := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem Periods.keyBy_nil (annual : Bool) (d? : Option String) (y : Nat) : Periods.keyBy [] annual d? y = some y := by
  cases d? with
  | none => rfl
  | some d => exact Periods.keyAt_nil annual d y

/-- The keys answering a line: `w` = the 2.10 reading, `annual` / `event` = the keys (`none`: no key covers the date). -/
structure KeyWhen where
  w : LineWhen
  annual : Option Nat
  event : Option Nat
  deriving Repr, Inhabited, BEq

/-- **The keys of a line** (module doc). -/
def keyWhen (ps : Periods) (lawDate : Option String) (g : CanonGlobal) : KeyWhen :=
  let w := lineWhen lawDate g
  { w, annual := ps.keyBy true (annualDate? lawDate g) w.year, event := ps.keyBy false (eventDate? lawDate g) w.eventYear }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem keyWhen_w (ps : Periods) (l : Option String) (g : CanonGlobal) : (keyWhen ps l g).w = lineWhen l g := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem keyWhen_nil_annual (l : Option String) (g : CanonGlobal) :
    (keyWhen [] l g).annual = some (lineWhen l g).year := Periods.keyBy_nil _ _ _
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem keyWhen_nil_event (l : Option String) (g : CanonGlobal) :
    (keyWhen [] l g).event = some (lineWhen l g).eventYear := Periods.keyBy_nil _ _ _

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- An undated line (no `"date"`, no `--date`) has the 2.10 keys, whatever the periods. -/
theorem keyWhen_undated (ps : Periods) (g : CanonGlobal) (h : lineDate? g = none) :
    (keyWhen ps none g).annual = some (lineWhen none g).year ∧
    (keyWhen ps none g).event = some (lineWhen none g).eventYear := by
  constructor
  · show ps.keyBy true (annualDate? none g) _ = _
    unfold annualDate?
    cases hasYearField g <;> simp [h, Periods.keyBy]
  · show ps.keyBy false (eventDate? none g) _ = _
    simp [eventDate?, h, Periods.keyBy]

/-- The entity as answered for the keys: its year is the annual key (2.10's `LineWhen.apply`). -/
def KeyWhen.apply (k : KeyWhen) (g : CanonGlobal) : CanonGlobal :=
  ({ k.w with year := k.annual.getD k.w.year } : LineWhen).apply g

/-- How a key is named in a grade-C line: the key, or the date no key covers. -/
def keyLabel (k : Option Nat) (d : String) : String :=
  match k with | some y => toString y | none => d

/-- The `unsupported` entry of a tax at a key or date no model covers. -/
def notModelledAt (c : Charge) (label : String) : String := s!"{c.oecd.code} {c.tax}: {label} not modelled (grade C)"

/-- `missingTaxes` with a label (a key or a date). -/
def missingTaxesAt (base : GlobalModel) (args : List String) (g : CanonGlobal) (label : String) (event : Bool) :
    List String :=
  (((base.computeGlobal args g).charges.filter (fun c => c.byEvent == event)).map (notModelledAt · label)).eraseDups

/-- The model of a key (`none`: no key, or a key no model answers). -/
def keyModel (ms : YearModels) (k : Option Nat) : Option GlobalModel := k.bind ms

/-- `datedOut` by keys: annual taxes from the annual key's model, event taxes from the event key's; every part without
a model is listed as grade C (with the date when no key covers it). -/
def datedOutK (base : GlobalModel) (ms : YearModels) (args : List String) (g : CanonGlobal) (k : KeyWhen) :
    OutGlobal :=
  let la := keyLabel k.annual k.w.date
  let le := keyLabel k.event k.w.date
  let oa := (keyModel ms k.annual).map (·.computeGlobal args g)
  let none0 : OutGlobal :=
    { id := g.id, country := base.code, currency := base.currency, pit := Json.null, charges := [], benefits := 0,
      covered := [], absent := [], notes := [], unsupported := [], gross := g.grossResources,
      assumed := base.inputNotes g }
  -- 2.13.0: one run only when the key is also the event date's calendar year; else the event taxes are run on the entity
  -- of the event year (`LineWhen.applyEvent`), as event families read their dates within `g.year`
  if k.annual == k.event && k.annual == some k.w.eventYear then
    match oa with
    | some o => o
    | none => { none0 with unsupported := missingTaxesAt base args g la false ++ missingTaxesAt base args g le true }
  else
    let oe := (keyModel ms k.event).map (·.computeGlobal args (k.w.applyEvent g))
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
        ++ (if oa.isSome then [] else missingTaxesAt base args g la false)
        ++ (if oe.isSome then [] else missingTaxesAt base args g le true) }

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Nothing is computed for a line no model of its keys covers**: no charge, no PIT line. -/
theorem datedOutK_unmodelled (base : GlobalModel) (ms : YearModels) (args : List String) (g : CanonGlobal)
    (k : KeyWhen) (ha : keyModel ms k.annual = none) (he : keyModel ms k.event = none) :
    (datedOutK base ms args g k).charges = [] ∧ (datedOutK base ms args g k).pit = Json.null := by
  unfold datedOutK
  simp only [ha, he, Option.map_none]
  split <;> simp_all

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A date outside every period yields no charges** (and no PIT line). -/
theorem datedOutK_gap (base : GlobalModel) (ms : YearModels) (args : List String) (g : CanonGlobal) (k : KeyWhen)
    (ha : k.annual = none) (he : k.event = none) :
    (datedOutK base ms args g k).charges = [] ∧ (datedOutK base ms args g k).pit = Json.null :=
  datedOutK_unmodelled base ms args g k (by simp [keyModel, ha]) (by simp [keyModel, he])

/-- The output line when the keys differ from the 2.10 years: the 2.0 output and `taxYear` (the annual key, `null`
for none), `eventDate`, `rulesOf` (`lawDate` with `--date`). -/
def datedJsonK (o : OutGlobal) (k : KeyWhen) (ms : YearModels) : Json :=
  let st (x : Option Nat) : Json := Json.str (match keyModel ms x, x with
    | some _, some y => toString y
    | _, _ => "not modelled")
  let j := o.toJson
  let j := j.setObjVal! TaxKernel.K.«taxYear».name (match k.annual with | some y => toJson y | none => Json.null)
  let j := j.setObjVal! TaxKernel.K.«eventDate».name (Json.str k.w.date)
  let j := j.setObjVal! TaxKernel.K.«rulesOf».name (Json.mkObj [("annual", st k.annual), ("event", st k.event)])
  match k.w.lawDate with
  | some d => j.setObjVal! TaxKernel.K.«lawDate».name (Json.str d)
  | none => j

/-- The 2.10 answer to an entity read as `w` (the body of `yearsLine`). -/
def yearsBody (base : GlobalModel) (ms : YearModels) (args : List String) (w : LineWhen) (g : CanonGlobal) : String :=
  if w.is2025 then
    match ms 2025 with
    | some m => Json.compress (m.computeGlobal args g).toJson
    | none => Json.compress (datedJson (datedOut base ms args (w.apply g) w) w ms)
  else Json.compress (datedJson (datedOut base ms args (w.apply g) w) w ms)
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem yearsLine_body (base : GlobalModel) (ms : YearModels) (args : List String) (lawDate : Option String)
    (line : String) :
    yearsLine base ms args lawDate line = gLine (fun g => yearsBody base ms args (lineWhen lawDate g) g) line := rfl

/-- **The 2.11 dispatcher**: keys equal to the 2.10 years give the 2.10 line; other keys answer by `datedOutK`. -/
def periodsLine (base : GlobalModel) (ms : YearModels) (ps : Periods) (args : List String) (lawDate : Option String)
    (line : String) : String :=
  gLine (fun g =>
    let k := keyWhen ps lawDate g
    if k.annual == some k.w.year && k.event == some k.w.eventYear then yearsBody base ms args k.w g
    else Json.compress (datedJsonK (datedOutK base ms args (k.apply g) k) k ms)) line

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Where the keys are the 2.10 years, the line is the 2.10 line, byte for byte.** -/
theorem periodsLine_agree (base : GlobalModel) (ms : YearModels) (ps : Periods) (args : List String)
    (lawDate : Option String) (line : String)
    (h : ∀ j g, Json.parse line = .ok j → parseGlobal j = .ok g →
      (keyWhen ps lawDate g).annual = some (lineWhen lawDate g).year ∧
      (keyWhen ps lawDate g).event = some (lineWhen lawDate g).eventYear) :
    periodsLine base ms ps args lawDate line = yearsLine base ms args lawDate line := by
  rw [yearsLine_body]
  unfold periodsLine
  apply gLine_congr
  intro j g hp hg
  obtain ⟨ha, he⟩ := h j g hp hg
  simp only [ha, he, keyWhen_w, beq_self_eq_true, Bool.and_self, ite_true]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **With no periods the dispatch equals 2.10's**, for every line and every `--date`. -/
theorem periodsLine_nil (base : GlobalModel) (ms : YearModels) (args : List String) (lawDate : Option String)
    (line : String) : periodsLine base ms [] args lawDate line = yearsLine base ms args lawDate line :=
  periodsLine_agree base ms [] args lawDate line (fun _ g _ _ => ⟨keyWhen_nil_annual lawDate g, keyWhen_nil_event lawDate g⟩)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **An undated line (no `"date"`, no `--date`; every `"year": 2025` line) is answered as in 2.10**, whatever the
periods. -/
theorem periodsLine_undated (base : GlobalModel) (ms : YearModels) (ps : Periods) (args : List String) (line : String)
    (h : ∀ j g, Json.parse line = .ok j → parseGlobal j = .ok g → lineDate? g = none) :
    periodsLine base ms ps args none line = yearsLine base ms args none line :=
  periodsLine_agree base ms ps args none line (fun j g hp hg => keyWhen_undated ps g (h j g hp hg))

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A 2025 line of a dated model with periods is the 2025 model's line** (undated, read as 2025). -/
theorem DatedModel.periodsLine_2025 (dm : DatedModel) (ps : Periods) (args : List String) (line : String)
    (hd : ∀ j g, Json.parse line = .ok j → parseGlobal j = .ok g → lineDate? g = none) (h25 : Line2025 line) :
    periodsLine dm.base dm.forYear ps args none line = globalLineV29 dm.base args line := by
  rw [periodsLine_undated dm.base dm.forYear ps args line hd]
  exact DatedModel.line_2025 dm args line h25

/-- `YYYYMMDD` as `YYYY-MM-DD`. -/
def ymdString (n : Nat) : String :=
  let p2 (k : Nat) : String := if k < 10 then s!"0{k}" else toString k
  s!"{n / 10000}-{p2 (n / 100 % 100)}-{p2 (n % 100)}"

def KeyPeriod.toJson (p : KeyPeriod) : Json :=
  Json.mkObj [("key", Lean.toJson p.key),
    ("annual", Json.arr #[Json.str (ymdString p.annualFrom), Json.str (ymdString p.annualTo)]),
    ("event", Json.arr #[Json.str (ymdString p.eventFrom), Json.str (ymdString p.eventTo)])]

/-- The kernel release that dispatches by periods (printed by `--years` of a model with periods). -/
def kernelVersionPeriods : String := "TaxKernel 2.11.0 (2026-11-22)"

/-- 2.23: `lineLoop` (total) with the cross-border switch read once, when the loop starts. -/
def periodsLoop (base : GlobalModel) (ms : YearModels) (ps : Periods) (args : List String)
    (lawDate : Option String) (h o : IO.FS.Stream) : IO Unit := do
  lineLoop (← CrossBorder.switchIO) lawDate (periodsLine base ms ps args lawDate) h o loopFuel

/-- `yearsRun` with periods; `--years` also prints the periods. -/
def periodsRun (base : GlobalModel) (ms : YearModels) (ps : Periods) (args : List String) : IO UInt32 := do
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  if rest.contains "--version" then
    IO.println (Json.compress (Json.mkObj [("country", Json.str base.code), ("name", Json.str base.name),
      ("currency", Json.str base.currency), ("year", Json.str (base.yearLabel.getD (toString base.year))), ("kernel", Json.str kernelVersionGlobal),
      ("schema", Json.str "global/2.0")]))
    return 0
  if rest.contains "--years" then
    IO.println (Json.compress (Json.mkObj [("country", Json.str base.code),
      ("years", Json.arr ((modelledYears ms).map (fun y => Lean.toJson y)).toArray),
      ("periods", Json.arr (ps.map KeyPeriod.toJson).toArray),
      ("kernel", Json.str kernelVersionPeriods), ("schema", Json.str "global/2.0")]))
    return 0
  let o ← IO.getStdout
  periodsLoop base ms ps rest lawDate (← IO.getStdin) o
  o.flush
  return 0

/-- The exe's `main` for a dated model with key periods: the 1.x `main` without `--global`. -/
def periodMain (legacy : List String → IO UInt32) (dm : DatedModel) (ps : Periods) (args : List String) :
    IO UInt32 :=
  if args.contains "--global" then periodsRun dm.base dm.forYear ps args else legacy args
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem periodMain_legacy (legacy : List String → IO UInt32) (dm : DatedModel) (ps : Periods) (args : List String)
    (h : args.contains "--global" = false) : periodMain legacy dm ps args = legacy args := by
  unfold periodMain; rw [h]; rfl

end TaxKernel.Global
