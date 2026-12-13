import TaxKernel.Global
import TaxKernel.Global2.Basket
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# TaxKernel.Global2.Flows (2.14.0, 2026-11-23): payment flows, for taxes charged on how money moves

Optional inputs, **absent by default**. A `--global` line may carry a top-level object `"flows"` with the entity's
annual amounts (whole units of the model's currency, as every other amount):

| key | meaning |
|---|---|
| `bankDebits` | money debited from the entity's bank and payment accounts in the year (payments, transfers to others, cash withdrawals), not counting transfers between its own accounts |
| `bankCredits` | money credited to those accounts in the year, not counting transfers between its own accounts |
| `savingsDebits` | the part of `bankDebits` made from savings accounts |
| `savingsCredits` | the part of `bankCredits` made to savings accounts |
| `chequesPaid` | cheques the entity drew that were paid in the year |
| `transfersSent` | electronic transfers the entity ordered to accounts of others |
| `cashWithdrawals` | cash withdrawn from bank and payment accounts (ATM or counter) |
| `cashPayments` | payments the entity made in cash against a receipt |
| `cashReceipts` | payments the entity received in cash and gave a receipt for (a business's cash takings) |
| `mobileMoneyWithdrawals` | cash withdrawn from mobile-money wallets |
| `mobileMoneyTransfers` | mobile-money transfers the entity sent to others |
| `airtime` | phone credit (airtime top-ups) bought |
| `telecomBills` | phone and internet subscriptions and usage billed |
| `date` (optional) | `"YYYY-MM-DD"`: the flows were made on that day (else the line's `"date"`; else spread evenly over the year) |

`{"id": "h1", "year": 2026, ..., "flows": {"bankDebits": 2400000, "bankCredits": 2500000, "airtime": 60000}}`

A key that is absent (or `null`) is **absent**; a value that is not a JSON number >= 0 is **unreadable**. Nothing in
the kernel before 2.14.0, and no model, reads `"flows"`: every existing model's output on every existing input is
unchanged (two-kernel check `global/kcheck214/compat214.json`).

`FlowLevy`: a rate (`rateNum / rateDen`, so 6 per mil = 6/1000 and 0,005 % = 5/100000) on one flow, optionally less
an exempt part read from another flow (`exemptFlow`, capped per year by `exemptCap`), in force on
`validFrom <= date < validTo` (as `ExciseRule`: `""` open; an undated line pays the window's share of the year by days,
a dated line pays in full when its date is in the window), for every entity or only households or companies.
`flowFamily name levies` books one charge per levy whose flow the line gives (event `"flows"`), and nothing for a levy
whose flow is absent: such a levy is **not computed**, never charged 0 as if computed. `flowNotes levies g` lists it
for `unsupported`: `"<oecd> <tax>: not computed: input absent (\"flows\".\"<key>\")"` (or `input unreadable`), only
when the levy applies to the entity in the line's year or on its date. A model adds both:
`families := [..., flowFamily name levies]`, `unsupported := fun _ g => ... ++ flowNotes levies g`.

Theorems: `readFlow_noFlows`, `FlowLevy.charges_absent` (no amount: no charge), `flowCharges_absent`,
`flowFamily_absent`, `flowFamily_noFlows` (a line without `"flows"` books nothing), `FlowLevy.note_absent` (an absent
flow of an applying levy is listed), `FlowLevy.note_given` (a given flow is not), `flowNote_noFlows`,
`FlowLevy.charges_given_length` (a given flow of an applying levy: exactly one charge), `FlowLevy.charges_open_due`.
-/

namespace TaxKernel.Global
open Lean

/-- The payment flows a line may give in its `"flows"` object. -/
inductive Flow where
  | bankDebits | bankCredits | savingsDebits | savingsCredits | chequesPaid | transfersSent | cashWithdrawals
  | cashPayments | cashReceipts | mobileMoneyWithdrawals | mobileMoneyTransfers | airtime | telecomBills
  deriving Repr, DecidableEq, Inhabited, BEq

namespace Flow
/-- The JSON key of the flow. -/
def key : Flow → String
  | bankDebits => "bankDebits" | bankCredits => "bankCredits" | savingsDebits => "savingsDebits"
  | savingsCredits => "savingsCredits" | chequesPaid => "chequesPaid" | transfersSent => "transfersSent"
  | cashWithdrawals => "cashWithdrawals" | cashPayments => "cashPayments" | cashReceipts => "cashReceipts"
  | mobileMoneyWithdrawals => "mobileMoneyWithdrawals" | mobileMoneyTransfers => "mobileMoneyTransfers"
  | airtime => "airtime" | telecomBills => "telecomBills"

def all : List Flow :=
  [bankDebits, bankCredits, savingsDebits, savingsCredits, chequesPaid, transfersSent, cashWithdrawals, cashPayments,
   cashReceipts, mobileMoneyWithdrawals, mobileMoneyTransfers, airtime, telecomBills]

def ofKey? (s : String) : Option Flow := all.find? (·.key == s)
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem ofKey_key (f : Flow) : ofKey? f.key = some f := by cases f <;> rfl
end Flow

/-- What a line says about one flow. -/
inductive FlowRead where
  /-- the line has no `"flows"` object, or the object has no such key (or `null`) -/
  | absent
  /-- the value is not a JSON number >= 0 (shown as given) -/
  | bad (shown : String)
  /-- whole units, half up -/
  | amount (a : Int)
  deriving Repr, DecidableEq, Inhabited, BEq

/-- The line's `"flows"` object; `none` when the key is missing or not an object. -/
def flowsObj? (j : Json) : Option Json :=
  match j.getObjVal? TaxKernel.K.«flows».name with
  | .ok (.obj kvs) => some (.obj kvs)
  | _ => none

/-- Read one value of the `"flows"` object. -/
def readFlowVal (v : Json) : FlowRead :=
  match v with
  | .null => .absent
  | .num n => if 0 ≤ numToInt n then .amount (numToInt n) else .bad v.compress
  | _ => .bad v.compress

/-- Read one flow of a line (its whole JSON, `CanonGlobal.raw`). -/
def readFlow (j : Json) (f : Flow) : FlowRead :=
  match flowsObj? j with
  | none => .absent
  | some o =>
    match o.getObjVal? f.key with
    | .ok v => readFlowVal v
    | .error _ => .absent

/-- The amount of a flow when the line gives a readable one. -/
def flowAmount? (g : CanonGlobal) (f : Flow) : Option Int :=
  match readFlow g.raw f with
  | .amount a => some a
  | _ => none

/-- The day the flows were made: `"flows"."date"`, else the line's `"date"`, else `""` (spread over the year). -/
def flowsDate (j : Json) : String :=
  match flowsObj? j with
  | some o =>
    match o.getObjVal? TaxKernel.K.«date».name with
    | .ok (.str s) => s
    | _ => TaxKernel.K.«date».str j
  | none => TaxKernel.K.«date».str j
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem readFlow_noFlows (j : Json) (h : flowsObj? j = none) (f : Flow) : readFlow j f = .absent := by
  simp [readFlow, h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem flowAmount_noFlows (g : CanonGlobal) (h : flowsObj? g.raw = none) (f : Flow) : flowAmount? g f = none := by
  simp [flowAmount?, readFlow_noFlows g.raw h f]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem flowAmount_of_read (g : CanonGlobal) (f : Flow) (a : Int) (h : readFlow g.raw f = .amount a) :
    flowAmount? g f = some a := by
  simp [flowAmount?, h]

/-- A tax on one payment flow. -/
structure FlowLevy where
  flow : Flow
  oecd : Oecd
  /-- the statute's name of the tax -/
  tax : String
  /-- the rate `rateNum / rateDen` of the base (6 per mil: 6 / 1000; 0,005 %: 5 / 100000) -/
  rateNum : Int
  rateDen : Int := 1
  /-- a flow whose amount is exempt from the base (e.g. `savingsDebits` within `bankDebits`) -/
  exemptFlow : Option Flow := none
  /-- at most this much of the exempt flow is exempt in a whole year (`none`: all of it); scaled like the flow -/
  exemptCap : Option Int := none
  /-- the levy applies to flows made on `validFrom <= date < validTo` (`""`: open), as `ExciseRule` -/
  validFrom : Option CalDay := none
  validTo : Option CalDay := none
  /-- the entities it applies to (`none`: every entity) -/
  entity : Option EntityKind := none
  level : Level := .central
  bearer : Bearer := .entity
  statute : String := ""
  deriving Inhabited

namespace FlowLevy

def openWindow (l : FlowLevy) : Bool := l.validFrom.isNone && l.validTo.isNone

/-- Days of `year` inside the levy's window. -/
def windowDays (l : FlowLevy) (year : Nat) : Nat := endDayOf year l.validTo - startDayOf year l.validFrom

/-- The levy applies on the line's date (a dated line) or for part of its year (an undated line). -/
def applies (l : FlowLevy) (year : Nat) (date : String) : Bool :=
  l.openWindow ||
    match dayOfYear? year date with
    | some d => decide (startDayOf year l.validFrom ≤ d) && decide (d < endDayOf year l.validTo)
    | none => decide (0 < l.windowDays year)

def forEntity (l : FlowLevy) (g : CanonGlobal) : Bool :=
  match l.entity with
  | none => true
  | some k => g.entity == k

/-- The part of an annual amount the window takes: all of it for an open window or a dated line, else the window's
days of the year. -/
def share (l : FlowLevy) (year : Nat) (date : String) (a : Int) : Int :=
  if l.openWindow || (dayOfYear? year date).isSome then a else scaleDays a (l.windowDays year) (daysInYear year)

/-- The exempt part of the base (0 when there is no exempt flow or the line does not give it). -/
def exemptPart (l : FlowLevy) (g : CanonGlobal) (year : Nat) (date : String) : Int :=
  match l.exemptFlow with
  | none => 0
  | some f =>
    match flowAmount? g f with
    | none => 0
    | some e =>
      match l.exemptCap with
      | none => l.share year date e
      | some c => min (l.share year date e) (l.share year date c)

def shareNote (l : FlowLevy) (year : Nat) (date : String) : String :=
  if l.openWindow || (dayOfYear? year date).isSome || l.windowDays year == daysInYear year then "" else
    s!"; {l.windowDays year}/{daysInYear year} of the year's flow"

def exemptNote (l : FlowLevy) (g : CanonGlobal) : String :=
  match l.exemptFlow with
  | none => ""
  | some f =>
    match flowAmount? g f with
    | none => s!"; exempt part (\"flows\".\"{f.key}\") not given: nothing exempted"
    | some _ => s!"; less the exempt \"flows\".\"{f.key}\"" ++
        (match l.exemptCap with | none => "" | some c => s!" (at most {c} a year)")

/-- The charge, when the line gives the flow and the levy applies; nothing otherwise. -/
def charges (l : FlowLevy) (g : CanonGlobal) : List Charge :=
  let date := flowsDate g.raw
  if l.forEntity g && l.applies g.year date then
    match flowAmount? g l.flow with
    | none => []
    | some a =>
      let ex := l.exemptPart g g.year date
      [charge l.oecd l.tax (l.share g.year date a) (fun b => max 0 (b - ex))
        (fun r => divR .down (r * l.rateNum) l.rateDen) (event := "flows") (level := l.level) (bearer := l.bearer)
        (statute := l.statute ++ l.shareNote g.year date ++ l.exemptNote g)]
  else []

/-- The `unsupported` line of a levy that applies but whose flow the line does not give (or gives unreadably). -/
def note? (l : FlowLevy) (g : CanonGlobal) : Option String :=
  if l.forEntity g && l.applies g.year (flowsDate g.raw) then
    match readFlow g.raw l.flow with
    | .amount _ => none
    | .absent => some s!"{l.oecd.code} {l.tax}: not computed: input absent (\"flows\".\"{l.flow.key}\")"
    | .bad v => some s!"{l.oecd.code} {l.tax}: not computed: input unreadable (\"flows\".\"{l.flow.key}\": {v})"
  else none
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem charges_absent (l : FlowLevy) (g : CanonGlobal) (h : flowAmount? g l.flow = none) : l.charges g = [] := by
  simp [charges, h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem charges_given_length (l : FlowLevy) (g : CanonGlobal) (a : Int) (h : flowAmount? g l.flow = some a)
    (ha : (l.forEntity g && l.applies g.year (flowsDate g.raw)) = true) : (l.charges g).length = 1 := by
  unfold charges
  simp [ha, h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem charges_not_applies (l : FlowLevy) (g : CanonGlobal)
    (ha : (l.forEntity g && l.applies g.year (flowsDate g.raw)) = false) : l.charges g = [] := by
  unfold charges
  simp [ha]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- An open levy without an exempt part: due = the flow × rate, rounded down. -/
theorem charges_open_due (l : FlowLevy) (g : CanonGlobal) (a : Int) (h : flowAmount? g l.flow = some a)
    (hf : l.forEntity g = true) (ho : l.openWindow = true) (he : l.exemptFlow = none) :
    (l.charges g).map (·.due) = [divR .down (max 0 a * l.rateNum) l.rateDen] := by
  simp [charges, hf, applies, ho, h, share, exemptPart, he, charge, appliedCredit, pos]
  generalize divR Round.down (max 0 a * l.rateNum) l.rateDen = q
  omega
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem note_absent (l : FlowLevy) (g : CanonGlobal) (ha : (l.forEntity g && l.applies g.year (flowsDate g.raw)) = true)
    (hr : readFlow g.raw l.flow = .absent) :
    l.note? g = some s!"{l.oecd.code} {l.tax}: not computed: input absent (\"flows\".\"{l.flow.key}\")" := by
  simp [note?, ha, hr]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem note_given (l : FlowLevy) (g : CanonGlobal) (a : Int) (hr : readFlow g.raw l.flow = .amount a) :
    l.note? g = none := by
  unfold note?
  split
  · simp [hr]
  · rfl

end FlowLevy

/-- Every levy's charges. -/
def flowCharges (ls : List FlowLevy) (g : CanonGlobal) : List Charge := ls.flatMap (·.charges g)

/-- One family for the levies of a model (covers their headings). -/
def flowFamily (name : String) (ls : List FlowLevy) : Family :=
  { name, covers := (ls.map (·.oecd)).eraseDups, run := fun _ g _ => flowCharges ls g }

/-- The `unsupported` lines of the levies that apply but whose flow is absent or unreadable. -/
def flowNotes (ls : List FlowLevy) (g : CanonGlobal) : List String := (ls.filterMap (·.note? g)).eraseDups
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem flowCharges_absent (ls : List FlowLevy) (g : CanonGlobal) (h : ∀ l ∈ ls, flowAmount? g l.flow = none) :
    flowCharges ls g = [] := by
  induction ls with
  | nil => rfl
  | cons l t ih =>
    unfold flowCharges at *
    rw [List.flatMap_cons, FlowLevy.charges_absent l g (h l (by simp)), ih (fun l' hl' => h l' (by simp [hl']))]
    rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem flowFamily_absent (name : String) (ls : List FlowLevy) (g : CanonGlobal) (args : List String)
    (prior : List Charge) (h : ∀ l ∈ ls, flowAmount? g l.flow = none) : (flowFamily name ls).run args g prior = [] :=
  flowCharges_absent ls g h

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A line without `"flows"` books no flow charge**, whatever the levies. -/
theorem flowFamily_noFlows (name : String) (ls : List FlowLevy) (g : CanonGlobal) (args : List String)
    (prior : List Charge) (h : flowsObj? g.raw = none) : (flowFamily name ls).run args g prior = [] :=
  flowFamily_absent name ls g args prior (fun l _ => flowAmount_noFlows g h l.flow)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Without `"flows"`, every levy that applies is listed (and nothing else). -/
theorem flowNote_noFlows (l : FlowLevy) (g : CanonGlobal) (h : flowsObj? g.raw = none)
    (ha : (l.forEntity g && l.applies g.year (flowsDate g.raw)) = true) : (l.note? g).isSome = true := by
  rw [FlowLevy.note_absent l g ha (readFlow_noFlows g.raw h l.flow)]
  rfl

def kernelVersionFlows : String := "TaxKernel 2.14.0 (2026-11-23)"

end TaxKernel.Global
