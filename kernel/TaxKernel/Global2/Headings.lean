import TaxKernel.Global2.Periods
import TaxKernel.Keys

/-!
# TaxKernel.Global2.Headings (2.12.0, 2026-11-22): a period per heading within a key

Under 2.11.0 a key has **one** annual period for all its annual taxes. Where the PIT year is fiscal but other annual
taxes run by the calendar year (MU, NA, ZA: CIT, employer contributions, payroll levies), a date between 1 January and
the start of the PIT key was answered "not modelled" for every annual tax. From 2.12.0 a model may give, per key, a
period to one **OECD heading** (`HeadingPeriod`, `family := none`) or to one **family** of a heading (the charges whose
tax name starts with `family`). Every heading or family without one keeps the key's annual period (the default), so a
model without heading periods answers exactly as 2.11.0 (`headingsLine_nil`).

* **annual charges**: each charge of a heading (or family) with periods is taken from the key whose period **for that
  heading** contains the annual date (`headingKey`, the same rule as 2.11: latest start; no period and the date's year a
  listed key: no key); every other annual charge, and the PIT line, from the key's annual period (2.11);
* **event charges**: the event date, as 2.11;
* a heading no key covers at the date: its charges are listed `"<oecd> <tax>: <date> not modelled (grade C)"` and none
  is booked (`headingsOut_gap`); other taxes are unaffected (`headingsOut_indep`, `headingsOut_main_indep`).

When every heading's key equals the key's annual key the line is the 2.11 line, byte for byte (`headingsLine_agree`):
every undated line, every `"year"` line, every date inside the same period for all headings.
-/

namespace TaxKernel.Global
open Lean TaxKernel

/-- A heading (its OECD heading, e.g. `.cit`; L057 D5: was its code as a String), or one family of it: the charges
whose typed id is one of `familyIds` (L057 D18; was: whose tax name starts with `family`). -/
structure HeadingSel where
  oecd : Oecd
  /-- the family's printed label (JSON `family`; never read by `hits`) -/
  family : Option String := none
  /-- L057 D18: the family's typed charge ids (`hits` reads these when `family` is set; was `c.tax.startsWith family`) -/
  familyIds : List ChargeId := []
  deriving Repr, Inhabited, DecidableEq

/-- The charge belongs to the heading (or family). -/
def HeadingSel.hits (s : HeadingSel) (c : Charge) : Bool :=
  c.oecd == s.oecd && (match s.family with | none => true | some _ => s.familyIds.any c.isId)

/-- The annual period (`YYYYMMDD`, both ends included) of one heading or family in one key. -/
structure HeadingPeriod where
  key : Nat
  /-- L057 D5: the heading (was its code as a String) -/
  oecd : Oecd
  family : Option String := none
  annualFrom : Nat
  annualTo : Nat
  /-- L057 D18: the family's typed charge ids (see `HeadingSel.familyIds`) -/
  familyIds : List ChargeId := []
  deriving Repr, Inhabited, BEq

/-- A model's heading periods (headings not listed follow the key's annual period). -/
abbrev HeadingPeriods := List HeadingPeriod

def HeadingPeriod.sel (h : HeadingPeriod) : HeadingSel := { oecd := h.oecd, family := h.family, familyIds := h.familyIds }

/-- The headings and families with periods: families first (a family wins over its whole heading). -/
def headingSels (hs : HeadingPeriods) : List HeadingSel :=
  ((hs.filter (·.family.isSome) ++ hs.filter (·.family.isNone)).map HeadingPeriod.sel).eraseDups

/-- The heading (or family) with periods an annual charge belongs to; `none`: the key's annual period. -/
def headingOf (ss : List HeadingSel) (c : Charge) : Option HeadingSel :=
  if c.byEvent then none else ss.find? (·.hits c)

/-- A key's period as seen by a heading: its own annual period in that key when it has one. -/
def HeadingPeriods.over (hs : HeadingPeriods) (s : HeadingSel) (p : KeyPeriod) : KeyPeriod :=
  match hs.find? (fun h => decide (h.sel = s) && h.key == p.key) with
  | some h => { p with annualFrom := h.annualFrom, annualTo := h.annualTo }
  | none => p

/-- The key periods of one heading. -/
def periodsFor (ps : Periods) (hs : HeadingPeriods) (s : HeadingSel) : Periods := ps.map (HeadingPeriods.over hs s)
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem periodsFor_nil (ps : Periods) (s : HeadingSel) : periodsFor ps [] s = ps := by
  have e : HeadingPeriods.over [] s = id := by funext p; rfl
  simp [periodsFor, e]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem HeadingPeriods.find?_filter_sel (hs : HeadingPeriods) (s : HeadingSel) (k : Nat) :
    (hs.filter (fun h => decide (h.sel = s))).find? (fun h => decide (h.sel = s) && h.key == k)
      = hs.find? (fun h => decide (h.sel = s) && h.key == k) := by
  induction hs with
  | nil => rfl
  | cons h t ih => by_cases e : h.sel = s <;> simp [List.find?_cons, e, ih]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A heading's periods depend only on its own entries.** -/
theorem periodsFor_filter (ps : Periods) (hs : HeadingPeriods) (s : HeadingSel) :
    periodsFor ps hs s = periodsFor ps (hs.filter (fun h => decide (h.sel = s))) s := by
  have e : HeadingPeriods.over hs s = HeadingPeriods.over (hs.filter (fun h => decide (h.sel = s))) s := by
    funext p; simp only [HeadingPeriods.over, HeadingPeriods.find?_filter_sel]
  unfold periodsFor; rw [e]

/-- **The key of a heading**: as the annual key (`keyWhen`), over the heading's periods. -/
def headingKey (ps : Periods) (hs : HeadingPeriods) (lawDate : Option String) (g : CanonGlobal) (s : HeadingSel) :
    Option Nat :=
  (periodsFor ps hs s).keyBy true (annualDate? lawDate g) (lineWhen lawDate g).year

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **No heading periods: every heading takes the key's annual key** (2.11). -/
theorem headingKey_nil (ps : Periods) (l : Option String) (g : CanonGlobal) (s : HeadingSel) :
    headingKey ps [] l g s = (keyWhen ps l g).annual := by
  unfold headingKey; rw [periodsFor_nil]; rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **The default is the key's period**: a heading without periods takes the key's annual key. -/
theorem headingKey_default (ps : Periods) (hs : HeadingPeriods) (l : Option String) (g : CanonGlobal)
    (s : HeadingSel) (h : ∀ x ∈ hs, x.sel ≠ s) : headingKey ps hs l g s = (keyWhen ps l g).annual := by
  have e : hs.filter (fun x => decide (x.sel = s)) = [] := by
    rw [List.filter_eq_nil_iff]; intro a ha; simpa using h a ha
  unfold headingKey; rw [periodsFor_filter, e, periodsFor_nil]; rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- An undated line (no annual date) has the line's year for every heading, as 2.11. -/
theorem headingKey_undated (ps : Periods) (hs : HeadingPeriods) (l : Option String) (g : CanonGlobal)
    (s : HeadingSel) (h : annualDate? l g = none) : headingKey ps hs l g s = (keyWhen ps l g).annual := by
  simp [headingKey, keyWhen, h, Periods.keyBy]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem latestStart_mem (a : Bool) : ∀ (l : List KeyPeriod) (p : KeyPeriod), latestStart a l = some p → p ∈ l
  | [], p, h => by simp [latestStart] at h
  | q :: qs, p, h => by
    simp only [latestStart] at h
    cases hq : latestStart a qs with
    | none => simp [hq] at h; simp [h]
    | some r =>
      by_cases hlt : (q.span a).1 < (r.span a).1
      · simp [hq, hlt] at h; subst h; exact List.mem_cons_of_mem _ (latestStart_mem a qs _ hq)
      · simp [hq, hlt] at h; simp [h]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The key a date selects is one whose period contains it, or the date's year when that is no listed key. -/
theorem Periods.keyAtN_spec (ps : Periods) (a : Bool) (n y k : Nat) (h : ps.keyAtN a n y = some k) :
    (∃ p ∈ ps, p.key = k ∧ p.holds a n = true) ∨ (k = y ∧ ¬ (ps.any (·.key == y) = true)) := by
  unfold Periods.keyAtN at h
  split at h
  · rename_i p hp
    have hm := List.mem_filter.mp (latestStart_mem a _ p hp)
    exact Or.inl ⟨p, hm.1, Option.some.inj h, hm.2⟩
  · split at h
    · simp at h
    · exact Or.inr ⟨(Option.some.inj h).symm, by assumption⟩

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A heading's key on a dated line is one whose period for that heading contains the date** (or the date's year
when it is no listed key: as 2.10, "not modelled" unless a model answers it). -/
theorem headingKey_holds (ps : Periods) (hs : HeadingPeriods) (l : Option String) (g : CanonGlobal) (s : HeadingSel)
    (k : Nat) (d : String) (n : Nat) (hk : headingKey ps hs l g s = some k) (hd : annualDate? l g = some d)
    (hn : dateKey? d = some n) :
    (∃ p ∈ periodsFor ps hs s, p.key = k ∧ p.holds true n = true) ∨
    (k = (lineWhen l g).year ∧ ¬ ((periodsFor ps hs s).any (·.key == (lineWhen l g).year) = true)) := by
  simp only [headingKey, Periods.keyBy, Periods.keyAt, hd, hn] at hk
  exact Periods.keyAtN_spec _ true n _ k hk

/-- The output of a key's model for the entity read as that key (`none`: no key or no model). -/
def keyOut (ms : YearModels) (args : List String) (g : CanonGlobal) (k : KeyWhen) (y : Option Nat) :
    Option OutGlobal :=
  (keyModel ms y).map (·.computeGlobal args (({ k with annual := y } : KeyWhen).apply g))

/-- The annual charges of one class (`none`: no heading period; `some s`: heading `s`) in an output. -/
def headingPart (ss : List HeadingSel) (o : Option OutGlobal) (cl : Option HeadingSel) : List Charge :=
  match o with
  | some o => o.charges.filter (fun c => !c.byEvent && decide (headingOf ss c = cl))
  | none => []

/-- The grade-C lines of one class when the key has no model. -/
def headingMissing (base : GlobalModel) (ms : YearModels) (args : List String) (g : CanonGlobal)
    (ss : List HeadingSel) (y : Option Nat) (label : String) (cl : Option HeadingSel) : List String :=
  if (keyModel ms y).isSome then []
  else (((base.computeGlobal args g).charges.filter (fun c => !c.byEvent && decide (headingOf ss c = cl))).map
    (notModelledAt · label)).eraseDups

/-- **The answer when some heading's key differs from the key's annual key**: the PIT line and the unlisted annual
charges from the annual key, each heading's charges from its own key, the event charges from the event key; every part
without a model listed as grade C. -/
def headingsOut (base : GlobalModel) (ms : YearModels) (args : List String) (ss : List HeadingSel)
    (hk : HeadingSel → Option Nat) (g : CanonGlobal) (k : KeyWhen) : OutGlobal :=
  let ga := k.apply g
  let om := keyOut ms args g k k.annual
  let oe := (keyModel ms k.event).map (·.computeGlobal args (k.w.applyEvent g))  -- 2.13.0: event year
  let og (s : HeadingSel) := keyOut ms args g k (hk s)
  let moved (s : HeadingSel) : Bool := hk s != k.annual
  let lab (y : Option Nat) := keyLabel y k.w.date
  let covA (o : Option OutGlobal) (keep : Oecd → Bool) : List Oecd :=
    match o with | some o => o.covered.filter (fun x => !x.byEvent && keep x) | none => []
  let nts (o : Option OutGlobal) : List String := match o with | some o => o.notes | none => []
  let uns (o : Option OutGlobal) : List String := match o with | some o => o.unsupported | none => []
  { id := ga.id, country := base.code, currency := base.currency,
    pit := match om with | some o => o.pit | none => Json.null,
    charges := headingPart ss om none ++ ss.flatMap (fun s => headingPart ss (og s) (some s))
      ++ (match oe with | some o => o.charges.filter (·.byEvent) | none => []),
    benefits := match om with | some o => o.benefits | none => 0,
    covered := (covA om (fun x => !ss.any (fun s => s.family.isNone && s.oecd == x && moved s))
      ++ ss.flatMap (fun s => if s.family.isNone then covA (og s) (fun x => x == s.oecd) else [])
      ++ (match oe with | some o => o.covered.filter (·.byEvent) | none => [])).eraseDups,
    absent := match om with | some o => o.absent | none => (match oe with | some o => o.absent | none => []),
    notes := (nts om ++ ss.flatMap (fun s => nts (og s)) ++ nts oe).eraseDups,
    assumed := (base.inputNotes ga ++ (match om with | some o => o.assumed | none => [])
      ++ ss.flatMap (fun s => match og s with | some o => o.assumed | none => [])
      ++ (match oe with | some o => o.assumed | none => [])).eraseDups,
    unsupported := (uns om ++ ss.flatMap (fun s => uns (og s)) ++ uns oe).eraseDups
      ++ headingMissing base ms args ga ss k.annual (lab k.annual) none
      ++ (ss.flatMap (fun s => headingMissing base ms args ga ss (hk s) (lab (hk s)) (some s))).eraseDups
      ++ (if oe.isSome then [] else missingTaxesAt base args ga (lab k.event) true),
    gross := ga.grossResources }

namespace Headings
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem filter_flatMap {α β} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).filter p = l.flatMap (fun a => (f a).filter p) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, List.filter_append, ih]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem flatMap_congr {α β} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem flatMap_nil {α β} {l : List α} {f : α → List β} (h : ∀ a ∈ l, f a = []) : l.flatMap f = [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]
    rfl
end Headings
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem headingPart_mem (ss : List HeadingSel) (o : Option OutGlobal) (cl : Option HeadingSel) (c : Charge)
    (h : c ∈ headingPart ss o cl) :
    ∃ x, o = some x ∧ c ∈ x.charges ∧ c.byEvent = false ∧ headingOf ss c = cl := by
  unfold headingPart at h
  cases o with
  | none => simp at h
  | some x =>
    simp only [List.mem_filter] at h
    obtain ⟨h1, h2⟩ := h
    rw [Bool.and_eq_true, decide_eq_true_iff] at h2
    exact ⟨x, rfl, h1, by simpa using h2.1, h2.2⟩
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem headingPart_filter_ne (ss : List HeadingSel) (o : Option OutGlobal) (cl cl' : Option HeadingSel)
    (e : cl ≠ cl') :
    (headingPart ss o cl).filter (fun c => !c.byEvent && decide (headingOf ss c = cl')) = [] := by
  rw [List.filter_eq_nil_iff]
  intro c hc
  obtain ⟨_, _, _, _, hcl⟩ := headingPart_mem ss o cl c hc
  simp [hcl, e]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A heading's charges come from its own key's model.** -/
theorem headingsOut_sel (base : GlobalModel) (ms : YearModels) (args : List String) (ss : List HeadingSel)
    (hk : HeadingSel → Option Nat) (g : CanonGlobal) (k : KeyWhen) (c : Charge) (s : HeadingSel)
    (hc : c ∈ (headingsOut base ms args ss hk g k).charges) (hb : c.byEvent = false) (hs : headingOf ss c = some s) :
    ∃ o, keyOut ms args g k (hk s) = some o ∧ c ∈ o.charges := by
  simp only [headingsOut, List.mem_append, List.mem_flatMap] at hc
  rcases hc with (h1 | ⟨s', _, h2⟩) | h3
  · obtain ⟨_, _, _, _, h⟩ := headingPart_mem _ _ _ _ h1
    rw [hs] at h; cases h
  · obtain ⟨x, hx, hcx, _, h⟩ := headingPart_mem _ _ _ _ h2
    rw [hs] at h; cases h
    exact ⟨x, hx, hcx⟩
  · split at h3 <;> simp [List.mem_filter, hb] at h3

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A heading no key covers books no charge.** -/
theorem headingsOut_gap (base : GlobalModel) (ms : YearModels) (args : List String) (ss : List HeadingSel)
    (hk : HeadingSel → Option Nat) (g : CanonGlobal) (k : KeyWhen) (s : HeadingSel) (hgap : hk s = none) :
    ∀ c ∈ (headingsOut base ms args ss hk g k).charges, c.byEvent = false → headingOf ss c ≠ some s := by
  intro c hc hb hs
  obtain ⟨o, ho, _⟩ := headingsOut_sel base ms args ss hk g k c s hc hb hs
  rw [hgap] at ho
  simp [keyOut, keyModel] at ho

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A heading's charge on a dated line is computed only inside that heading's period**: it comes from the model of
a key `y` whose period for the heading contains the date (or the date's year, when no listed key). -/
theorem headings_charge_in_period (base : GlobalModel) (ms : YearModels) (ps : Periods) (hs : HeadingPeriods)
    (args : List String) (l : Option String) (g : CanonGlobal) (c : Charge) (s : HeadingSel) (d : String) (n : Nat)
    (hc : c ∈ (headingsOut base ms args (headingSels hs) (headingKey ps hs l g) g (keyWhen ps l g)).charges)
    (hb : c.byEvent = false) (hcl : headingOf (headingSels hs) c = some s)
    (hd : annualDate? l g = some d) (hn : dateKey? d = some n) :
    ∃ y o, headingKey ps hs l g s = some y ∧ keyOut ms args g (keyWhen ps l g) (some y) = some o ∧ c ∈ o.charges ∧
      ((∃ p ∈ periodsFor ps hs s, p.key = y ∧ p.holds true n = true) ∨
       (y = (lineWhen l g).year ∧ ¬ ((periodsFor ps hs s).any (·.key == (lineWhen l g).year) = true))) := by
  obtain ⟨o, ho, hco⟩ := headingsOut_sel base ms args _ _ g _ c s hc hb hcl
  cases hy : headingKey ps hs l g s with
  | none => rw [hy] at ho; simp [keyOut, keyModel] at ho
  | some y => rw [hy] at ho; exact ⟨y, o, rfl, ho, hco, headingKey_holds ps hs l g s y d n hy hd hn⟩

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Headings are independent**: the charges of heading `s` depend only on `s`'s key. -/
theorem headingsOut_indep (base : GlobalModel) (ms : YearModels) (args : List String) (ss : List HeadingSel)
    (hk hk' : HeadingSel → Option Nat) (g : CanonGlobal) (k : KeyWhen) (s : HeadingSel) (h : hk s = hk' s) :
    (headingsOut base ms args ss hk g k).charges.filter (fun c => !c.byEvent && decide (headingOf ss c = some s)) =
    (headingsOut base ms args ss hk' g k).charges.filter (fun c => !c.byEvent && decide (headingOf ss c = some s)) := by
  simp only [headingsOut, List.filter_append, Headings.filter_flatMap]
  congr 2
  apply Headings.flatMap_congr
  intro s' _
  by_cases e : s' = s
  · subst e; rw [h]
  · have e' : some s' ≠ some s := fun h' => e (Option.some.inj h')
    exact (headingPart_filter_ne _ _ _ _ e').trans (headingPart_filter_ne _ _ _ _ e').symm

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Other taxes are unaffected**: the annual charges without heading periods do not depend on any heading's key. -/
theorem headingsOut_main_indep (base : GlobalModel) (ms : YearModels) (args : List String) (ss : List HeadingSel)
    (hk hk' : HeadingSel → Option Nat) (g : CanonGlobal) (k : KeyWhen) :
    (headingsOut base ms args ss hk g k).charges.filter (fun c => !c.byEvent && decide (headingOf ss c = none)) =
    (headingsOut base ms args ss hk' g k).charges.filter (fun c => !c.byEvent && decide (headingOf ss c = none)) := by
  simp only [headingsOut, List.filter_append, Headings.filter_flatMap]
  congr 2
  have e : ∀ s' : HeadingSel, some s' ≠ (none : Option HeadingSel) := fun _ h' => by cases h'
  exact (Headings.flatMap_nil (fun s' _ => headingPart_filter_ne _ _ _ _ (e s'))).trans
    (Headings.flatMap_nil (fun s' _ => headingPart_filter_ne _ _ _ _ (e s'))).symm

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The PIT line is the annual key's, whatever the headings' keys. -/
theorem headingsOut_pit (base : GlobalModel) (ms : YearModels) (args : List String) (ss : List HeadingSel)
    (hk hk' : HeadingSel → Option Nat) (g : CanonGlobal) (k : KeyWhen) :
    (headingsOut base ms args ss hk g k).pit = (headingsOut base ms args ss hk' g k).pit := rfl

/-- The output line with heading keys: `datedJsonK`'s, plus `rulesOfHeadings` for each heading whose key differs. -/
def headingsJson (o : OutGlobal) (k : KeyWhen) (ss : List HeadingSel) (hk : HeadingSel → Option Nat)
    (ms : YearModels) : Json :=
  let st (x : Option Nat) : Json := Json.str (match keyModel ms x, x with
    | some _, some y => toString y
    | _, _ => "not modelled")
  let row (s : HeadingSel) : Json := Json.mkObj ([("oecd", Json.str s.oecd.code)] ++
    (match s.family with | some f => [("family", Json.str f)] | none => []) ++
    [("taxYear", match hk s with | some y => toJson y | none => Json.null), ("rules", st (hk s))])
  (datedJsonK o k ms).setObjVal! TaxKernel.K.«rulesOfHeadings».name
    (Json.arr ((ss.filter (fun s => hk s != k.annual)).map row).toArray)

/-- The 2.11 answer to an entity (the body of `periodsLine`). -/
def periodsBody (base : GlobalModel) (ms : YearModels) (ps : Periods) (args : List String) (lawDate : Option String)
    (g : CanonGlobal) : String :=
  let k := keyWhen ps lawDate g
  if k.annual == some k.w.year && k.event == some k.w.eventYear then yearsBody base ms args k.w g
  else Json.compress (datedJsonK (datedOutK base ms args (k.apply g) k) k ms)
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem periodsLine_body (base : GlobalModel) (ms : YearModels) (ps : Periods) (args : List String)
    (lawDate : Option String) (line : String) :
    periodsLine base ms ps args lawDate line = gLine (periodsBody base ms ps args lawDate) line := rfl

/-- The 2.12 answer to an entity: the 2.11 answer when every heading's key is the annual key, else `headingsOut`. -/
def headingsBody (base : GlobalModel) (ms : YearModels) (ps : Periods) (hs : HeadingPeriods) (args : List String)
    (lawDate : Option String) (g : CanonGlobal) : String :=
  let k := keyWhen ps lawDate g
  let ss := headingSels hs
  let hk := headingKey ps hs lawDate g
  if ss.all (fun s => hk s == k.annual) then periodsBody base ms ps args lawDate g
  else Json.compress (headingsJson (headingsOut base ms args ss hk g k) k ss hk ms)

/-- **The 2.12 dispatcher.** -/
def headingsLine (base : GlobalModel) (ms : YearModels) (ps : Periods) (hs : HeadingPeriods) (args : List String)
    (lawDate : Option String) (line : String) : String :=
  gLine (headingsBody base ms ps hs args lawDate) line

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Where every heading's key is the key's annual key, the line is the 2.11 line, byte for byte.** -/
theorem headingsLine_agree (base : GlobalModel) (ms : YearModels) (ps : Periods) (hs : HeadingPeriods)
    (args : List String) (lawDate : Option String) (line : String)
    (h : ∀ j g, Json.parse line = .ok j → parseGlobal j = .ok g →
      ∀ s ∈ headingSels hs, headingKey ps hs lawDate g s = (keyWhen ps lawDate g).annual) :
    headingsLine base ms ps hs args lawDate line = periodsLine base ms ps args lawDate line := by
  rw [periodsLine_body]
  unfold headingsLine
  apply gLine_congr
  intro j g hp hg
  have hall : (headingSels hs).all (fun s => headingKey ps hs lawDate g s == (keyWhen ps lawDate g).annual)
      = true := by
    rw [List.all_eq_true]; intro s hs'; rw [h j g hp hg s hs']; exact beq_self_eq_true _
  unfold headingsBody
  dsimp only
  rw [ite_cond_eq_true _ _ (eq_true hall)]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **With no heading periods the dispatch equals 2.11's**, for every line and every `--date`. -/
theorem headingsLine_nil (base : GlobalModel) (ms : YearModels) (ps : Periods) (args : List String)
    (lawDate : Option String) (line : String) :
    headingsLine base ms ps [] args lawDate line = periodsLine base ms ps args lawDate line :=
  headingsLine_agree base ms ps [] args lawDate line (fun _ g _ _ s _ => headingKey_nil ps lawDate g s)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- No key periods and no heading periods: the 2.10 dispatch. -/
theorem headingsLine_nil_nil (base : GlobalModel) (ms : YearModels) (args : List String) (lawDate : Option String)
    (line : String) : headingsLine base ms [] [] args lawDate line = yearsLine base ms args lawDate line := by
  rw [headingsLine_nil, periodsLine_nil]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A line with no annual date (no `--date`; a `"year"` line, or no `"date"`) is answered as in 2.11.** -/
theorem headingsLine_undated (base : GlobalModel) (ms : YearModels) (ps : Periods) (hs : HeadingPeriods)
    (args : List String) (lawDate : Option String) (line : String)
    (h : ∀ j g, Json.parse line = .ok j → parseGlobal j = .ok g → annualDate? lawDate g = none) :
    headingsLine base ms ps hs args lawDate line = periodsLine base ms ps args lawDate line :=
  headingsLine_agree base ms ps hs args lawDate line
    (fun j g hp hg s _ => headingKey_undated ps hs lawDate g s (h j g hp hg))

def HeadingPeriod.toJson (h : HeadingPeriod) : Json :=
  Json.mkObj ([("key", Lean.toJson h.key), ("oecd", Json.str h.oecd.code)] ++
    (match h.family with | some f => [("family", Json.str f)] | none => []) ++
    [("annual", Json.arr #[Json.str (ymdString h.annualFrom), Json.str (ymdString h.annualTo)])])

/-- The kernel release with heading periods (printed by `--years` of a model with heading periods). -/
def kernelVersionHeadings : String := "TaxKernel 2.12.0 (2026-11-22)"

/-- 2.23: `lineLoop` (total) with the cross-border switch read once, when the loop starts. -/
def headingsLoop (base : GlobalModel) (ms : YearModels) (ps : Periods) (hs : HeadingPeriods)
    (args : List String) (lawDate : Option String) (h o : IO.FS.Stream) : IO Unit := do
  lineLoop (← CrossBorder.switchIO) lawDate (headingsLine base ms ps hs args lawDate) h o loopFuel

/-- `periodsRun` with heading periods; `--years` also prints them. -/
def headingsRun (base : GlobalModel) (ms : YearModels) (ps : Periods) (hs : HeadingPeriods) (args : List String) :
    IO UInt32 := do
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
      ("headings", Json.arr (hs.map HeadingPeriod.toJson).toArray),
      ("kernel", Json.str kernelVersionHeadings), ("schema", Json.str "global/2.0")]))
    return 0
  let o ← IO.getStdout
  headingsLoop base ms ps hs rest lawDate (← IO.getStdin) o
  o.flush
  return 0

/-- The exe's `main` for a dated model with key periods and heading periods: the 1.x `main` without `--global`. -/
def headingMain (legacy : List String → IO UInt32) (dm : DatedModel) (ps : Periods) (hs : HeadingPeriods)
    (args : List String) : IO UInt32 :=
  if args.contains "--global" then headingsRun dm.base dm.forYear ps hs args else legacy args
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem headingMain_legacy (legacy : List String → IO UInt32) (dm : DatedModel) (ps : Periods) (hs : HeadingPeriods)
    (args : List String) (h : args.contains "--global" = false) : headingMain legacy dm ps hs args = legacy args := by
  unfold headingMain; rw [h]; rfl

end TaxKernel.Global
