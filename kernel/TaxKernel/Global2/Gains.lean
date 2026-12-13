import TaxKernel.Global2.Events
import TaxKernel.Keys

/-!
# TaxKernel.Global2.Gains (2.13.1, 2026-11-22): gains taxed in an annual income-tax year follow that year

A charge on a disposal (typed flag `Charge.onDisposal`, L057 reviewer D20) is an event charge: from 2.10 it is answered by the event key (the
calendar year of its date by default) and from 2.13.0 run in that calendar year. That is right for charges levied on the
transaction itself (final withholding on a sale, transfer and stamp duties, securities transaction taxes) but not for a
gain that is taxed as part of an **annual** income-tax year (stacked or scale gains, an annual CGT with an annual exempt
amount, income-year inclusion): AU's 2025-08-15 disposal belongs to income year 2025-26 (key 2026), UK's 2025-03-15
disposal to tax year 2024-25 (key 2024).

From 2.13.1 a model may list such families (`gains : List HeadingSel`, reviewer 2026-11-22; generated in
`<Ns>/Periods.lean` by `global/kcheck2131/gen2131.py`, Main `gainsMain`). A disposal charge of a listed family
(`annualGainSel`) is answered by **its heading key** (`annualGainKey` = 2.12 `headingKey` over the family's periods: the
key's annual period unless the summary gives the family its own) on a line with disposals, priced with that key's model run as that key
(`keyOut`); no key, or no model of it: grade C (`"<oecd> <tax>: <key or date> not modelled (grade C)"`). Every other
charge is the 2.13.0 answer (`headingsOut`).

Guarantees: no gains listed = 2.13.0 (`annualGainsLine_nil`); when every listed family's key is the event key and the
event date's calendar year (every undated line, every date-only line inside one key's periods), and on every line without disposals, the line is
the 2.13.0 line byte for byte (`annualGainsBody_agree`, `annualGainsBody_nodisp`); a listed gain is only ever charged from its own key's model
(`annualGainsOut_mem`), none without a key (`annualGainsOut_gap`); other charges are 2.13.0's (`annualGainsOut_other`);
the key's period for that family holds the date (`headingKey_holds`).
-/

namespace TaxKernel.Global
open Lean TaxKernel

/-- The listed family a charge's gain belongs to: a disposal charge hit by a listed selector (the first). -/
def annualGainSel (gs : List HeadingSel) (c : Charge) : Option HeadingSel :=
  if c.onDisposal then gs.find? (·.hits c) else none

/-- **The key of a listed gain family**: the 2.12 heading key over the family's periods. -/
def annualGainKey (ps : Periods) (hs : HeadingPeriods) (lawDate : Option String) (g : CanonGlobal) (s : HeadingSel) :
    Option Nat :=
  headingKey ps hs lawDate g s

/-- The gain charges of family `s` in an output. -/
def annualGainPart (gs : List HeadingSel) (o : Option OutGlobal) (s : HeadingSel) : List Charge :=
  match o with
  | some o => o.charges.filter (fun c => decide (annualGainSel gs c = some s))
  | none => []

/-- An `unsupported` line of family `s` (its oecd and family prefix). -/
def HeadingSel.hitsLine (s : HeadingSel) (u : String) : Bool :=
  u.startsWith (s.oecd.code ++ " " ++ s.family.getD "")

/-- The grade-C lines of family `s` at a key no model answers (named from the base model). -/
def annualGainMissing (base : GlobalModel) (ms : YearModels) (args : List String) (g : CanonGlobal)
    (gs : List HeadingSel) (y : Option Nat) (label : String) (s : HeadingSel) : List String :=
  if (keyModel ms y).isSome then [] else
  (((base.computeGlobal args g).charges.filter (fun c => decide (annualGainSel gs c = some s))).map
    (notModelledAt · label)).eraseDups

/-- **The answer with listed gain families**: the 2.13.0 answer (`headingsOut`) without the listed gains, plus each
family's gains from its own key's model (run as that key); a family without a model: grade C. -/
def annualGainsOut (base : GlobalModel) (ms : YearModels) (args : List String) (ss : List HeadingSel)
    (hk : HeadingSel → Option Nat) (gs : List HeadingSel) (dk : HeadingSel → Option Nat) (g : CanonGlobal)
    (k : KeyWhen) : OutGlobal :=
  let o := headingsOut base ms args ss hk g k
  let og (s : HeadingSel) := keyOut ms args g k (dk s)
  let lab (y : Option Nat) := keyLabel y k.w.date
  let mine (u : String) : Bool := gs.any (·.hitsLine u)
  { o with
    charges := o.charges.filter (fun c => (annualGainSel gs c).isNone) ++ gs.flatMap (fun s => annualGainPart gs (og s) s),
    notes := (o.notes ++ gs.flatMap (fun s => match og s with | some x => x.notes | none => [])).eraseDups,
    unsupported := (o.unsupported.filter (fun u => !mine u)
      ++ gs.flatMap (fun s => match og s with
        | some x => x.unsupported.filter s.hitsLine
        | none => annualGainMissing base ms args (k.apply g) gs (dk s) (lab (dk s)) s)).eraseDups }

/-- The output line: 2.12's `headingsJson` and `rulesOfGains` (each listed family whose key is not the event key). -/
def annualGainsJson (o : OutGlobal) (k : KeyWhen) (ss : List HeadingSel) (hk : HeadingSel → Option Nat)
    (gs : List HeadingSel) (dk : HeadingSel → Option Nat) (ms : YearModels) : Json :=
  let st (x : Option Nat) : Json := Json.str (match keyModel ms x, x with
    | some _, some y => toString y
    | _, _ => "not modelled")
  let row (s : HeadingSel) : Json := Json.mkObj ([("oecd", Json.str s.oecd.code)] ++
    (match s.family with | some f => [("family", Json.str f)] | none => []) ++
    [("taxYear", match dk s with | some y => toJson y | none => Json.null), ("rules", st (dk s))])
  (headingsJson o k ss hk ms).setObjVal! TaxKernel.K.«rulesOfGains».name
    (Json.arr ((gs.filter (fun s => dk s != some k.w.eventYear)).map row).toArray)

/-- The 2.13.1 answer to an entity: the 2.13.0 answer when every listed family's key is the event key and the event
date's calendar year, else `annualGainsOut`. -/
def annualGainsBody (base : GlobalModel) (ms : YearModels) (ps : Periods) (hs : HeadingPeriods)
    (gs : List HeadingSel) (args : List String) (lawDate : Option String) (g : CanonGlobal) : String :=
  let k := keyWhen ps lawDate g
  let dk := annualGainKey ps hs lawDate g
  if g.disposals.isEmpty || gs.all (fun s => dk s == some k.w.eventYear && k.event == some k.w.eventYear) then
    headingsBody base ms ps hs args lawDate g
  else
    let ss := headingSels hs
    let hk := headingKey ps hs lawDate g
    Json.compress (annualGainsJson (annualGainsOut base ms args ss hk gs dk g k) k ss hk gs dk ms)

/-- **The 2.13.1 dispatcher.** -/
def annualGainsLine (base : GlobalModel) (ms : YearModels) (ps : Periods) (hs : HeadingPeriods)
    (gs : List HeadingSel) (args : List String) (lawDate : Option String) (line : String) : String :=
  gLine (annualGainsBody base ms ps hs gs args lawDate) line

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **No listed gain families: the 2.13.0 line**, byte for byte. -/
theorem annualGainsLine_nil (base : GlobalModel) (ms : YearModels) (ps : Periods) (hs : HeadingPeriods)
    (args : List String) (lawDate : Option String) (line : String) :
    annualGainsLine base ms ps hs [] args lawDate line = headingsLine base ms ps hs args lawDate line := by
  unfold annualGainsLine headingsLine
  congr 1
  funext g
  simp [annualGainsBody]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Every listed family keyed by the event key and the event date's calendar year: the 2.13.0 answer.** -/
theorem annualGainsBody_agree (base : GlobalModel) (ms : YearModels) (ps : Periods) (hs : HeadingPeriods)
    (gs : List HeadingSel) (args : List String) (lawDate : Option String) (g : CanonGlobal)
    (h : ∀ s ∈ gs, annualGainKey ps hs lawDate g s = some (keyWhen ps lawDate g).w.eventYear ∧
      (keyWhen ps lawDate g).event = some (keyWhen ps lawDate g).w.eventYear) :
    annualGainsBody base ms ps hs gs args lawDate g = headingsBody base ms ps hs args lawDate g := by
  have hall : gs.all (fun s => annualGainKey ps hs lawDate g s == some (keyWhen ps lawDate g).w.eventYear &&
      (keyWhen ps lawDate g).event == some (keyWhen ps lawDate g).w.eventYear) = true := by
    simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact h
  simp only [annualGainsBody, hall, Bool.or_true, ite_true]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A line without disposals is the 2.13.0 line** (only disposals give gains). -/
theorem annualGainsBody_nodisp (base : GlobalModel) (ms : YearModels) (ps : Periods) (hs : HeadingPeriods)
    (gs : List HeadingSel) (args : List String) (lawDate : Option String) (g : CanonGlobal)
    (h : g.disposals = []) :
    annualGainsBody base ms ps hs gs args lawDate g = headingsBody base ms ps hs args lawDate g := by
  simp only [annualGainsBody, h, List.isEmpty_nil, Bool.true_or, ite_true]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem annualGainPart_sel (gs : List HeadingSel) (o : Option OutGlobal) (s : HeadingSel) (c : Charge)
    (hc : c ∈ annualGainPart gs o s) : ∃ x, o = some x ∧ c ∈ x.charges ∧ annualGainSel gs c = some s := by
  unfold annualGainPart at hc
  cases o with
  | none => simp at hc
  | some x =>
    simp only [List.mem_filter, decide_eq_true_eq] at hc
    exact ⟨x, rfl, hc.1, hc.2⟩

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A listed gain is charged only from its own key's model**, run as that key. -/
theorem annualGainsOut_mem (base : GlobalModel) (ms : YearModels) (args : List String) (ss : List HeadingSel)
    (hk : HeadingSel → Option Nat) (gs : List HeadingSel) (dk : HeadingSel → Option Nat) (g : CanonGlobal)
    (k : KeyWhen) (c : Charge) (s : HeadingSel) (hc : c ∈ (annualGainsOut base ms args ss hk gs dk g k).charges)
    (hs : annualGainSel gs c = some s) : ∃ x, keyOut ms args g k (dk s) = some x ∧ c ∈ x.charges := by
  simp only [annualGainsOut, List.mem_append, List.mem_filter, List.mem_flatMap] at hc
  rcases hc with ⟨_, hn⟩ | ⟨s', _, hm⟩
  · rw [hs] at hn; simp at hn
  · obtain ⟨x, hx, hcx, hsel⟩ := annualGainPart_sel gs _ s' c hm
    rw [hs] at hsel
    cases hsel
    exact ⟨x, hx, hcx⟩

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The model of a key run as that key: `keyOut` gives the entity the key's year. -/
theorem keyOut_year (k : KeyWhen) (y : Nat) (g : CanonGlobal) :
    ((({ k with annual := some y } : KeyWhen)).apply g).year = y := by
  simp only [KeyWhen.apply, apply_year, Option.getD_some]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A listed family without a key books no gain** (it is grade C). -/
theorem annualGainsOut_gap (base : GlobalModel) (ms : YearModels) (args : List String) (ss : List HeadingSel)
    (hk : HeadingSel → Option Nat) (gs : List HeadingSel) (dk : HeadingSel → Option Nat) (g : CanonGlobal)
    (k : KeyWhen) (s : HeadingSel) (h : dk s = none) (c : Charge)
    (hc : c ∈ (annualGainsOut base ms args ss hk gs dk g k).charges) : annualGainSel gs c ≠ some s := by
  intro hs
  obtain ⟨x, hx, _⟩ := annualGainsOut_mem base ms args ss hk gs dk g k c s hc hs
  simp [keyOut, keyModel, h] at hx

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Every other charge is the 2.13.0 answer's.** -/
theorem annualGainsOut_other (base : GlobalModel) (ms : YearModels) (args : List String) (ss : List HeadingSel)
    (hk : HeadingSel → Option Nat) (gs : List HeadingSel) (dk : HeadingSel → Option Nat) (g : CanonGlobal)
    (k : KeyWhen) :
    (annualGainsOut base ms args ss hk gs dk g k).charges.filter (fun c => (annualGainSel gs c).isNone)
      = (headingsOut base ms args ss hk g k).charges.filter (fun c => (annualGainSel gs c).isNone) := by
  simp only [annualGainsOut, List.filter_append, List.filter_filter, Bool.and_self]
  have : (gs.flatMap (fun s => annualGainPart gs (keyOut ms args g k (dk s)) s)).filter
      (fun c => (annualGainSel gs c).isNone) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    simp only [List.mem_flatMap] at hc
    obtain ⟨s, _, hm⟩ := hc
    obtain ⟨_, _, _, hsel⟩ := annualGainPart_sel gs _ s c hm
    simp [hsel]
  rw [this, List.append_nil]

/-- The kernel release with listed gain families (printed by `--years` of such a model). -/
def kernelVersionGains : String := "TaxKernel 2.13.1 (2026-11-22)"

def HeadingSel.toJson (s : HeadingSel) : Json :=
  Json.mkObj ([("oecd", Json.str s.oecd.code)] ++ (match s.family with | some f => [("family", Json.str f)] | none => []))

/-- 2.23: `lineLoop` (total) with the cross-border switch read once, when the loop starts. -/
def annualGainsLoop (base : GlobalModel) (ms : YearModels) (ps : Periods) (hs : HeadingPeriods)
    (gs : List HeadingSel) (args : List String) (lawDate : Option String) (h o : IO.FS.Stream) : IO Unit := do
  lineLoop (← CrossBorder.switchIO) lawDate (annualGainsLine base ms ps hs gs args lawDate) h o loopFuel

/-- `headingsRun` with listed gain families; `--years` also prints them. -/
def annualGainsRun (base : GlobalModel) (ms : YearModels) (ps : Periods) (hs : HeadingPeriods)
    (gs : List HeadingSel) (args : List String) : IO UInt32 := do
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
      ("gains", Json.arr (gs.map HeadingSel.toJson).toArray),
      ("kernel", Json.str kernelVersionGains), ("schema", Json.str "global/2.0")]))
    return 0
  let o ← IO.getStdout
  annualGainsLoop base ms ps hs gs rest lawDate (← IO.getStdin) o
  o.flush
  return 0

/-- The exe's `main` for a dated model with key periods, heading periods and listed annual gain families. -/
def gainsMain (legacy : List String → IO UInt32) (dm : DatedModel) (ps : Periods) (hs : HeadingPeriods)
    (gs : List HeadingSel) (args : List String) : IO UInt32 :=
  if args.contains "--global" then annualGainsRun dm.base dm.forYear ps hs gs args else legacy args
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem gainsMain_legacy (legacy : List String → IO UInt32) (dm : DatedModel) (ps : Periods) (hs : HeadingPeriods)
    (gs : List HeadingSel) (args : List String) (h : args.contains "--global" = false) :
    gainsMain legacy dm ps hs gs args = legacy args := by
  unfold gainsMain; rw [h]; rfl

end TaxKernel.Global
