import TaxKernel.Global2.Headings

/-!
# TaxKernel.Global2.Events (2.13.0, 2026-11-22): event taxes read their date in its own calendar year

Kernels 2.10-2.12 ran the event-key model (VAT, excises, customs, transfer duties, disposals) on the entity as read for
the **annual** taxes: `g.year` = the annual key (2.11 `KeyWhen.apply`; a fiscal key, IN key 2025 = FY 2025-26), or the
line's `"year"` (2.10 `datedOut`). Event families read their dates within `g.year` (`Basket.dayOfYear?` clamps a date of
another year to the first or the last day), so in a fiscal-year model a line dated 1 January - 31 March 2026 (annual key
2025, event key 2026) priced key 2026's DatedVat periods and ExciseRule / Customs windows as of 31 December 2025: the
last VAT period from day 0 of 2026, an excise window ending in 2026 closed (no charge). The same held for a line whose
`"year"` differs from its `"date"`'s year, and for a fiscal key whose annual and event key agree on a date of another
calendar year (HT key 2027 from 1 October 2026).

From 2.13.0 the event taxes are always run on the entity of the **event date's calendar year** (`LineWhen.applyEvent`:
`year`, the household's year and, with `--date`, the line's `"year"`), in `datedOut` (2.10), `datedOutK` (2.11, which
now runs one model once only when its key is also that calendar year) and `headingsOut` (2.12). Annual taxes, the PIT
line and every undated or 2025 line are unchanged (the 2.10 / 2.11 / 2.12 guarantees still hold: no signature changed).

Theorems: `datedOut_event`, `datedOutK_event`, `headingsOut_event` (the event charges of each are the event model's
charges for an entity whose year and household year are the event date's calendar year), `LineWhen.applyEvent_year`,
`LineWhen.applyEvent_household_year`, `LineWhen.applyEvent_same` (Years.lean), `filter_byEvent_false`/`_true`.
-/

namespace TaxKernel.Global
open Lean TaxKernel

def kernelVersionEvents : String := "TaxKernel 2.13.0 (2026-11-22)"
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem filter_byEvent_false (l : List Charge) :
    (l.filter (fun c => c.byEvent == false)).filter (·.byEvent) = [] := by
  induction l with
  | nil => rfl
  | cons c t ih => by_cases h : c.byEvent <;> simp_all
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem filter_byEvent_true (l : List Charge) :
    (l.filter (fun c => c.byEvent == true)).filter (·.byEvent) = l.filter (·.byEvent) := by
  induction l with
  | nil => rfl
  | cons c t ih => by_cases h : c.byEvent <;> simp_all
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem apply_year (w : LineWhen) (g : CanonGlobal) : (w.apply g).year = w.year := by
  simp only [LineWhen.apply]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem apply_household_year (w : LineWhen) (g : CanonGlobal) : (w.apply g).household.year = w.year := by
  simp only [LineWhen.apply]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **2.10 dispatcher: the event charges are the event model's for the event date's calendar year.** -/
theorem datedOut_event (base : GlobalModel) (ms : YearModels) (args : List String) (g0 : CanonGlobal) (w : LineWhen)
    (m : GlobalModel) (hm : ms w.eventYear = some m) :
    ∃ e : CanonGlobal, e.year = w.eventYear ∧ e.household.year = w.eventYear ∧
      (datedOut base ms args (w.apply g0) w).charges.filter (·.byEvent)
        = (m.computeGlobal args e).charges.filter (·.byEvent) := by
  by_cases h : w.eventYear = w.year
  · refine ⟨w.apply g0, by rw [apply_year, h], by rw [apply_household_year, h], ?_⟩
    have hm' : ms w.year = some m := h ▸ hm
    simp [datedOut, h, hm']
  · refine ⟨w.applyEvent (w.apply g0), w.applyEvent_year _, w.applyEvent_household_year _, ?_⟩
    cases ha : ms w.year <;> simp [datedOut, h, hm, ha]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **2.11 dispatcher: the event charges are the event key's model's, run for the event date's calendar year.** -/
theorem datedOutK_event (base : GlobalModel) (ms : YearModels) (args : List String) (g0 : CanonGlobal) (k : KeyWhen)
    (m : GlobalModel) (hm : keyModel ms k.event = some m) :
    ∃ e : CanonGlobal, e.year = k.w.eventYear ∧ e.household.year = k.w.eventYear ∧
      (datedOutK base ms args (k.apply g0) k).charges.filter (·.byEvent)
        = (m.computeGlobal args e).charges.filter (·.byEvent) := by
  by_cases h : k.annual = k.event ∧ k.annual = some k.w.eventYear
  · obtain ⟨h1, h2⟩ := h
    refine ⟨k.apply g0, ?_, ?_, ?_⟩
    · simp only [KeyWhen.apply, apply_year, h2, Option.getD_some]
    · simp only [KeyWhen.apply, apply_household_year, h2, Option.getD_some]
    · have hm' : keyModel ms k.annual = some m := h1 ▸ hm
      have hc : (k.annual == k.event && k.annual == some k.w.eventYear) = true := by rw [h2, ← h1, h2]; simp
      unfold datedOutK
      simp only [hc, ite_true, hm', Option.map_some]
  · have hc : (k.annual == k.event && k.annual == some k.w.eventYear) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases h1 : k.annual = k.event
      · exact Or.inr (fun h2 => h ⟨h1, h2⟩)
      · exact Or.inl h1
    refine ⟨k.w.applyEvent (k.apply g0), k.w.applyEvent_year _, k.w.applyEvent_household_year _, ?_⟩
    unfold datedOutK
    cases keyModel ms k.annual <;> simp [hc, hm, List.filter_append]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem headingPart_byEvent (ss : List HeadingSel) (o : Option OutGlobal) (cl : Option HeadingSel) :
    (headingPart ss o cl).filter (·.byEvent) = [] := by
  unfold headingPart
  cases o with
  | none => rfl
  | some x =>
    simp only [List.filter_filter]
    apply List.filter_eq_nil_iff.mpr
    intro c _
    cases c.byEvent <;> simp

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **2.12 dispatcher: the event charges are the event key's model's, run for the event date's calendar year**,
whatever the heading keys. -/
theorem headingsOut_event (base : GlobalModel) (ms : YearModels) (args : List String) (ss : List HeadingSel)
    (hk : HeadingSel → Option Nat) (g : CanonGlobal) (k : KeyWhen) (m : GlobalModel)
    (hm : keyModel ms k.event = some m) :
    (headingsOut base ms args ss hk g k).charges.filter (·.byEvent)
      = (m.computeGlobal args (k.w.applyEvent g)).charges.filter (·.byEvent) := by
  unfold headingsOut
  simp only [hm, Option.map_some, List.filter_append, headingPart_byEvent, Headings.filter_flatMap,
    List.filter_filter, Bool.and_self, List.nil_append]
  rw [Headings.flatMap_nil (fun _ _ => rfl), List.nil_append]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The event entity of a line answered by `periodsLine` / `headingsLine` has the event date's calendar year. -/
theorem keyWhen_event_year (ps : Periods) (l : Option String) (g : CanonGlobal) :
    ((keyWhen ps l g).w.applyEvent g).year = (lineWhen l g).eventYear := by
  rw [LineWhen.applyEvent_year, keyWhen_w]

end TaxKernel.Global
