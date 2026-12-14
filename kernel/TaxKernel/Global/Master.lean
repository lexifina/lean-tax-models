import TaxKernel.Global.Types
import TaxKernel.Keys

/-!
# TaxKernel.Global.Master (2.0.0): the master equation every jurisdiction implements

## The equation

For an entity `g` (a household or a company), a jurisdiction's model produces a list of **charges**. A charge is one
application of one tax to one base (the year's income, one disposal, one inheritance, one purchase, the consumption
basket, one payment abroad):

    due(charge)  = schedule(relief(base)) − credit          credit ≤ schedule(relief(base)) unless refundable
    tax(g, k)    = Σ { due(c) | c ∈ charges(g), oecd(c) = k }       for every OECD heading k
    total(g)     = Σ_k tax(g, k)  = Σ_{c ∈ charges(g)} (schedule_c(relief_c(base_c)) − credit_c)
    net(g)       = gross income(g) + benefits(g) − Σ { due(c) | c borne by the entity }

`Charge` stores the four stages (`base`, `relieved`, `gross`, `credit`) next to `due`, and `charge` is the only
constructor models need: it applies the relief and the schedule and caps a non-refundable credit, so every charge a
model builds satisfies `Charge.WF` (`due = gross − credit`) by construction (`charge_wf`), and the total is the sum
of the equation's terms (`total_eq_master`).

## The model

    structure GlobalModel where
      pit      : List String → HouseholdLine → Json         -- the 1.x model, unchanged (its output line, verbatim)
      route    : CanonGlobal → HouseholdLine                -- what the PIT model sees (default: the 1.x household)
      families : List Family                        -- each: List String → CanonGlobal → List Charge → List Charge
      absent   : List Absent                        -- headings the jurisdiction does not levy, with the citation
    GlobalModel.computeGlobal : GlobalModel → List String → CanonGlobal → OutGlobal

Families run in order and see every earlier charge, so a later tax can credit an earlier one (CIT credited against
the shareholder's dividend tax in an imputation system, trade tax credited against income tax, a wealth-tax cap that
reads the income tax). The PIT model's own lines come first (`legacyCharges`: income tax, surtaxes and local income
tax under 1100, employee contributions under 2100).

## Backward compatibility (the theorems at the end)

* `ofCountry k` wraps any 1.x `Country`: `pit := fun args c => (k.computeWith args c).toJson`, no families.
* `ofCountry_pit`: for every entity, its `pit` is the 1.x output on the household (`rfl`).
* `adapter_unchanged`: for every 1.x household `c`, `((ofCountry k).computeGlobal args (ofCanon c)).pit` is exactly
  `(k.computeWith args c).toJson`, the line the 1.x exe prints (`rfl`).
* `withFamily_charges`: adding a family appends its charges and changes nothing computed before it (in particular
  never the PIT output), so regional builders can add families one at a time without touching each other.
* `conservative_pit`: any model whose `pit` is the 1.x model and whose `route` returns the household for a 1.x input
  keeps every 1.x output unchanged.
-/

namespace TaxKernel.Global
open Lean TaxKernel

/-- Sum of a list of integers (structural, for proofs). -/
def isum : List Int → Int
  | [] => 0
  | x :: xs => x + isum xs
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem isum_append (a b : List Int) : isum (a ++ b) = isum a + isum b := by
  induction a with
  | nil => simp [isum]
  | cons x xs ih => simp [isum, ih]; omega
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem isum_nonneg (l : List Int) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ isum l := by
  induction l with
  | nil => simp [isum]
  | cons x xs ih =>
    simp only [isum]
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    omega

/-- Government level that levies a charge. -/
inductive Level where
  | central | state | local | social
  deriving Repr, DecidableEq, Inhabited, BEq

def Level.name : Level → String
  | .central => "central" | .state => "state" | .local => "local" | .social => "social"

/-- Who bears the charge in the net-position identity: the entity itself, its employer (employer contributions on
the entity's wages), the entity as a consumer (VAT and excises inside the prices it pays; VAT a business remits on its
supplies), or the recipient of a payment the entity makes (tax withheld at source on payments abroad). -/
inductive Bearer where
  | entity | employer | consumer | withheld
  deriving Repr, DecidableEq, Inhabited, BEq

def Bearer.name : Bearer → String
  | .entity => "entity" | .employer => "employer" | .consumer => "consumer" | .withheld => "withheld"

/-- L057 (reviewer D9 2026-12-12): a charge's typed identity. A rule that later selects or changes charges (a year patch, a
wrapper, a refund step) selects them by this id, never by the text of their `tax` or `statute`, which stay provenance and
output text. A model declares one constant per rule it needs to select (`def royaltyWht : ChargeId := ⟨"cd.royaltyWht"⟩`,
compared as a value: a misspelt id does not compile); the rule that makes the charge sets it (`Charge.withId`, or the
`chargeId` of a kernel rule record: `WhtRule`, `SectorRule`, `SectorCorp`). The name is never printed. -/
structure ChargeId where
  name : String
  deriving Repr, DecidableEq, Inhabited, BEq, Hashable

/-- L057 (reviewer D11 2026-12-12): the typed kind of the charges later rules pick by what was charged: `basket`, the VAT
inside a household's consumption basket (`Vat.basketCharge`); `supplies`, a business's VAT on its supplies less input tax
(`Vat.businessCharge`). The making rule sets it (`charge ... (eventTag := some .basket)`) and the printed event text is
derived from it (`ChargeEvent.label`), so a rule selects such a charge by the tag, never by comparing the text. -/
inductive ChargeEvent where
  | basket
  | supplies
  /-- an excise charge on one good of the basket (`Excise.charges`; reviewer D11 K3) -/
  | goods (g : Good)
  /-- a household's rental income charged as such (reviewer D11 K4) -/
  | householdRent
  deriving Repr, DecidableEq, Inhabited, BEq

/-- The event text a tagged charge prints (unchanged from the text the making rules wrote before the tag). -/
def ChargeEvent.label : ChargeEvent → String
  | .basket => "basket"
  | .supplies => "supplies"
  | .goods g => g.name
  | .householdRent => "household rent"

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D11): a good's name reads back as the good (`Good.ofString` is the inverse of `Good.name`). -/
theorem Good.ofString_name (g : Good) : Good.ofString g.name = g := by
  cases g <;> simp [Good.ofString, Good.all, Good.name, List.find?]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem Good.name_injective (a b : Good) (h : a.name = b.name) : a = b := by
  rw [← Good.ofString_name a, h, Good.ofString_name]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem Good.name_ne_basket (g : Good) : g.name ≠ "basket" := by cases g <;> simp [Good.name]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem Good.name_ne_supplies (g : Good) : g.name ≠ "supplies" := by cases g <;> simp [Good.name]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem Good.name_ne_householdRent (g : Good) : g.name ≠ "household rent" := by cases g <;> simp [Good.name]

/-- One application of one tax to one base. -/
structure Charge where
  oecd : Oecd
  /-- the statute's name of the tax ("Körperschaftsteuer", "Impuesto al Valor Agregado") -/
  tax : String
  /-- what was charged ("year", "disposal 1", "inheritance 1", "basket", "payment 2") -/
  event : String := "year"
  level : Level := .central
  bearer : Bearer := .entity
  /-- statutory base before reliefs -/
  base : Int
  /-- base after reliefs (allowances, exemptions, indexation, inclusion rates) -/
  relieved : Int
  /-- schedule applied to the relieved base -/
  gross : Int
  /-- credits applied against this charge -/
  credit : Int := 0
  due : Int
  /-- the provision(s) the charge follows -/
  statute : String := ""
  /-- L057 (reviewer D9): the typed identity later rules select the charge by (`none`: no rule selects it); not printed -/
  chargeId : Option ChargeId := none
  /-- L057 (reviewer D10 2026-12-12): the `incomes` record (its index) the charge is for, set by the making rule
  (`charge ... (record := some i)`); `none`: not tagged. Later rules select a record's charges by it, not by the event
  text; not printed -/
  record : Option Nat := none
  /-- L057 (reviewer D10 2026-12-12): the property transfer (index in the line's `"property"."transfers"`) the charge is for,
  set by `TransferLevy.chargeAt`; `none`: not a transfer charge. Later rules split a property's charges by it, not by the
  event text; not printed -/
  transfer : Option Nat := none
  /-- L057 (reviewer D11 2026-12-12): the typed kind of what was charged, for the charges later rules pick by it (`none`:
  not such a charge); the making rule sets it and `event` is then its label. Not printed -/
  eventTag : Option ChargeEvent := none
  /-- L057 (reviewer D11 2026-12-12): the `disposals` record (its index) the charge is for, set by the making rules whose
  event is "disposal N" (`charge ... (disposal := some i)`); `none`: not tagged. Later rules pick a disposal's charges by
  it, not by the event text; not printed -/
  disposal : Option Nat := none
  /-- L057 (reviewer D19 2026-12-13): the charge is on the entity's disposals (one record or several): set by the making rule
  (`charge ... (onDisposal := true)`, or `disposal := some i`). Kernel rules that treat disposal charges apart (byEvent,
  annual gain families) read this flag, not the event text; not printed -/
  onDisposal : Bool := false
  /-- L057 (reviewer D21 2026-12-13): the `paymentsAbroad` record (its index) a withholding charge is for, set by
  `Wht.chargeOf` / `StateWht.chargeOf`; `none`: not tagged. Later rules match the same payment's charge by it, not by the
  event text; not printed -/
  payment : Option Nat := none
  /-- L057 (reviewer D21): the `purchases` record (its index) a transfer-duty charge is for, set by `TransferDuty.charges`;
  not printed -/
  purchase : Option Nat := none
  /-- L057 (reviewer D21): the `assets` record (its index) a local asset-tax charge is for, set by `LocalTax.charges`;
  not printed -/
  asset : Option Nat := none
  /-- L057 (reviewer D21): the household adult (its index) a per-adult charge is for, set by the making rule; `none`: not
  tagged (for example a company payroll charge); not printed -/
  adult : Option Nat := none
  deriving Repr, Inhabited

/-- L057 (reviewer D9): the charge tagged with `i`. -/
def Charge.withId (c : Charge) (i : ChargeId) : Charge := { c with chargeId := some i }

/-- L057 (reviewer D9): the charge tagged with the id, if any (`none`: unchanged). -/
def Charge.withIdOpt (c : Charge) : Option ChargeId → Charge
  | none => c
  | some i => c.withId i

/-- L057 (reviewer D11): the charge was made as a `k` charge (a typed test; the event text is not read). -/
def Charge.isEvent (c : Charge) (k : ChargeEvent) : Bool := decide (c.eventTag = some k)

/-- L057 (reviewer D9): the charge carries id `i` (a typed test; the charge's text is not read). -/
def Charge.isId (c : Charge) (i : ChargeId) : Bool := decide (c.chargeId = some i)

/-- The master equation holds for the charge. -/
def Charge.WF (c : Charge) : Prop := c.due = c.gross - c.credit

/-- A credit as applied: a refundable credit in full, a non-refundable one up to the (non-negative) gross. -/
def appliedCredit (refundable : Bool) (credit gross : Int) : Int :=
  if refundable then credit else min (pos credit) (pos gross)

/-- **The constructor every model uses**: `due = schedule(relief(base)) − credit`. -/
def charge (oecd : Oecd) (tax : String) (base : Int) (relief : Int → Int) (schedule : Int → Int)
    (credit : Int := 0) (refundable : Bool := false) (event : String := "year") (level : Level := .central)
    (bearer : Bearer := .entity) (statute : String := "") (record : Option Nat := none)
    (eventTag : Option ChargeEvent := none) (disposal : Option Nat := none)
    (chargeId : Option ChargeId := none) (onDisposal : Bool := false) : Charge :=
  let relieved := relief base
  let gross := schedule relieved
  let cr := appliedCredit refundable credit gross
  { oecd, tax, event := (eventTag.map ChargeEvent.label).getD event, level, bearer, base, relieved, gross, credit := cr,
    due := gross - cr, statute, record, eventTag, disposal, chargeId, onDisposal := onDisposal || disposal.isSome }

/-- A charge whose amount is computed elsewhere (a 1.x line, a figure taken from another part): base = relieved =
gross = due, no credit. -/
def flatCharge (oecd : Oecd) (tax : String) (amount : Int) (event : String := "year") (level : Level := .central)
    (bearer : Bearer := .entity) (statute : String := "") (base : Int := amount) (record : Option Nat := none)
    (eventTag : Option ChargeEvent := none) (disposal : Option Nat := none)
    (chargeId : Option ChargeId := none) (onDisposal : Bool := false) : Charge :=
  { oecd, tax, event := (eventTag.map ChargeEvent.label).getD event, level, bearer, base, relieved := base, gross := amount,
    credit := 0, due := amount, statute, record, eventTag, disposal, chargeId, onDisposal := onDisposal || disposal.isSome }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem charge_wf (oecd tax base relief schedule credit refundable event level bearer statute)
    {record eventTag disposal chargeId onDisposal} :
    (charge oecd tax base relief schedule credit refundable event level bearer statute (record := record)
      (eventTag := eventTag) (disposal := disposal) (chargeId := chargeId) (onDisposal := onDisposal)).WF := by
  simp [charge, Charge.WF]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem flatCharge_wf (oecd tax amount event level bearer statute base)
    {record eventTag disposal chargeId onDisposal} :
    (flatCharge oecd tax amount event level bearer statute base (record := record) (eventTag := eventTag)
      (disposal := disposal) (chargeId := chargeId) (onDisposal := onDisposal)).WF := by
  simp [flatCharge, Charge.WF]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The master equation term by term: the due amount is the schedule of the relieved base less the applied credit. -/
theorem charge_due (oecd tax base relief schedule credit refundable event level bearer statute) :
    (charge oecd tax base relief schedule credit refundable event level bearer statute).due
      = schedule (relief base) - appliedCredit refundable credit (schedule (relief base)) := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A non-refundable credit never makes a non-negative schedule's charge negative. -/
theorem charge_nonneg (oecd tax base relief schedule credit event level bearer statute)
    (h : 0 ≤ schedule (relief base)) :
    0 ≤ (charge oecd tax base relief schedule credit false event level bearer statute).due := by
  simp only [charge, appliedCredit]
  simp only [Bool.false_eq_true, ↓reduceIte, pos]
  omega

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D13): the making rule's `chargeId` argument is the charge's typed id (`isId` reads it, never `tax`). -/
theorem charge_chargeId (oecd tax base relief schedule credit refundable event level bearer statute record eventTag
    disposal) (i : ChargeId) :
    (charge oecd tax base relief schedule credit refundable event level bearer statute record eventTag disposal
      (some i)).isId i = true := by
  simp [charge, Charge.isId]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem flatCharge_chargeId (oecd tax amount event level bearer statute base record eventTag disposal) (i : ChargeId) :
    (flatCharge oecd tax amount event level bearer statute base record eventTag disposal (some i)).isId i = true := by
  simp [flatCharge, Charge.isId]

/-- A heading the jurisdiction does not levy, with the provision that shows it (absence is cited, not assumed). -/
structure Absent where
  oecd : Oecd
  /-- the provision that shows the heading is not levied: provenance text, printed in `"notLevied"` (L057, reviewer D4
  2026-12-12: no rule reads it; a model's own `#guard`s may check that it cites its source) -/
  why : String
  deriving Repr, Inhabited

/-- L057 (reviewer D12 2026-12-12): a family's typed identity. A rule that later picks one family of a model's list (a
patch wrapper: "rewrite the corporate family") picks it by this id (`Family.isFamily`), never by comparing the text of
its `name`, which stays the printed label. The family's definition sets it (`Family.withFamilyId`); a rewrite
`{ f with run := … }` keeps it. Never printed. -/
structure FamilyId where
  name : String
  deriving Repr, DecidableEq, Inhabited, BEq, Hashable

/-- One tax family of a model (e.g. the corporate income tax with its trade tax): the headings it books under, and
its charges given the entity and every charge computed before it. -/
structure Family where
  name : String
  covers : List Oecd
  run : List String → CanonGlobal → List Charge → List Charge
  /-- L057 (reviewer D12): the typed identity later rules pick the family by (`none`: no rule picks it); not printed -/
  id : Option FamilyId := none

/-- L057 (reviewer D12): the family tagged with `i` (its definition's identity). -/
def Family.withFamilyId (f : Family) (i : FamilyId) : Family := { f with id := some i }

/-- L057 (reviewer D12): `f` is family `g` or a rewrite of it (`{ g with run := … }`): `f` carries `g`'s id. Never true when
`g` has no id, so an untagged family is never picked by accident. A typed test; no name is read. -/
def Family.isFamily (f g : Family) : Bool :=
  match g.id with
  | some i => decide (f.id = some i)
  | none => false

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem Family.isFamily_self (g : Family) (i : FamilyId) : (g.withFamilyId i).isFamily (g.withFamilyId i) = true := by
  simp [Family.isFamily, Family.withFamilyId]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A rewrite of a family's run keeps its identity. -/
theorem Family.isFamily_run (f g : Family) (r : List String → CanonGlobal → List Charge → List Charge) :
    ({ f with run := r }).isFamily g = f.isFamily g := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem Family.isFamily_untagged (f g : Family) (h : g.id = none) : f.isFamily g = false := by
  simp [Family.isFamily, h]

/-- Read a JSON number as whole units (half up), 0 when absent. -/
def jInt (j : Json) (k : String) : Int := intField j k

/-- L057 (reviewer D13 2026-12-12): the typed identities of the three fixed lines of a 1.x output (`legacyCharges`). A rule
that later picks the 1.x income tax, local income tax or employee contributions picks them by these ids
(`c.isId legacyIncomeTaxId`), never by comparing the charge's `tax` text ("incomeTax", …), which stays the printed label. -/
def legacyIncomeTaxId : ChargeId := ⟨"kernel.legacy.incomeTax"⟩
def legacyLocalIncomeTaxId : ChargeId := ⟨"kernel.legacy.localIncomeTax"⟩
def legacyEmployeeSocialId : ChargeId := ⟨"kernel.legacy.employeeSocial"⟩

/-- L057 (reviewer D16 2026-12-12, K10): the typed identity of a surtax line of a 1.x output (`legacyCharges`), one per
surtax key of the 1.x model ("CEHR", "OntarioHealthPremium", …). The key is the 1.x output's own field name; a model that
later picks a surtax line declares the id once (`def cehrId : ChargeId := legacySurtaxId "CEHR"`) and tests `c.isId`,
never the charge's `tax` text, which stays the printed label. -/
def legacySurtaxId (key : String) : ChargeId := ⟨"kernel.legacy.surtax." ++ key⟩

/-- The charges the 1.x output line already holds: income tax, each surtax and the local income tax under 1100,
employee contributions under 2100. -/
def legacyCharges (j : Json) : List Charge :=
  let surt : List (String × Int) := match j.getObjVal? TaxKernel.K.«surtaxes».name with
    | .ok (.obj kvs) => kvs.toList.map fun (k, v) => (k, match v with | .num n => numToInt n | _ => 0)
    | _ => []
  [(flatCharge .pit "incomeTax" (jInt j TaxKernel.K.«incomeTax».name) (statute := "1.x model")).withId legacyIncomeTaxId]
  ++ surt.map (fun (k, v) => flatCharge .pit k v (statute := "1.x model") (chargeId := some (legacySurtaxId k)))
  ++ [(flatCharge .pit "localIncomeTax" (jInt j TaxKernel.K.«localIncomeTax».name) (level := .local) (statute := "1.x model")).withId legacyLocalIncomeTaxId,
      (flatCharge .sscEmployee "employeeSocial" (jInt j TaxKernel.K.«employeeSocial».name) (level := .social) (statute := "1.x model")).withId legacyEmployeeSocialId]
-- provenance: property (L057 reviewer D13: the three fixed 1.x lines carry their typed ids; reviewer D16 (K10): a surtax line the id of its key)
#guard (legacyCharges (Json.mkObj [("incomeTax", (5 : Int)), ("localIncomeTax", (3 : Int)), ("employeeSocial", (2 : Int)),
    ("surtaxes", Json.mkObj [("CEHR", (1 : Int))])])).map (·.chargeId) ==
  [some legacyIncomeTaxId, some (legacySurtaxId "CEHR"), some legacyLocalIncomeTaxId, some legacyEmployeeSocialId]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem legacyCharges_wf (j : Json) : ∀ c ∈ legacyCharges j, c.WF := by
  intro c hc
  simp only [legacyCharges, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil] at hc
  rcases hc with ((h | h) | ⟨⟨k, v⟩, _, h⟩) | (h | h | h) <;> (try subst h) <;> (try (rw [← h])) <;>
    first | exact flatCharge_wf .. | (simp at h) | simp [Charge.withId, flatCharge, Charge.WF]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem legacyCharges_bearer (j : Json) : ∀ c ∈ legacyCharges j, c.bearer = .entity := by
  intro c hc
  simp only [legacyCharges, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil] at hc
  rcases hc with ((h | h) | ⟨⟨k, v⟩, _, h⟩) | (h | h | h) <;> (try subst h) <;> (try (rw [← h])) <;>
    first | rfl | (simp at h)

/-- A jurisdiction model of kernel 2.0. -/
structure GlobalModel where
  /-- the country code: an output label and the jurisdiction the loops print (L057, reviewer D4 2026-12-12: read only to
  label output and usage text) -/
  code : String
  name : String := ""
  currency : String
  /-- the tax year, the key `DatedModel.forLine` matches a line's year against (`m.year == y`). L057 (reviewer D5
  2026-12-12): a `Nat` (was its text; every year model's is its plan's year, `GlobalModel.forYear_year`; the base's is
  its 1.x `Country.year` read as a number, or 0 when that is a label such as "2025-26" (`yearLabel`): as its text did,
  it then equals no calendar year) -/
  year : Nat := 2025
  /-- the year as the 1.x model names it, when that is not the number (`"2025-26"`): printed by `--version` only -/
  yearLabel : Option String := none
  /-- the 1.x model (its output line), unchanged -/
  pit : List String → HouseholdLine → Json
  /-- the household the PIT model sees; must return `g.household` for a 1.x entity (`RouteConservative`) -/
  route : CanonGlobal → HouseholdLine := fun g => g.household
  /-- how the PIT output is booked as charges -/
  pitCharges : Json → List Charge := legacyCharges
  families : List Family := []
  absent : List Absent := []
  notes : List String := []
  /-- what this entity holds that the model does not compute (listed, never silently dropped) -/
  unsupported : List String → CanonGlobal → List String := fun _ _ => []
  /-- L057 (reviewer D10 2026-12-12): the line's input values that fall outside one of the model's declared vocabularies
  (a place, a kind, a sub-category the model reads into a closed type with an `other` text constructor), each named:
  printed in `"assumedInputs"` (`OutGlobal.toJson`, `LineGuard.withAssumedInputs` keeps them), never matched silently -/
  inputNotes : CanonGlobal → List String := fun _ => []

/-- Gross resources of an entity for the net position: a household's 1.x gross income plus its extra income items,
realised gains and the inheritances and gifts it receives; a company's profit before tax. -/
def CanonGlobal.grossResources (g : CanonGlobal) : Int :=
  if g.entity == .company then g.company.profit
  else g.household.gross + isum (g.incomes.map (·.amount)) + isum (g.disposals.map (·.gain))
    + isum (g.transfers.map (·.statutoryValue))

/-- What a model returns for one entity. -/
structure OutGlobal where
  id : String
  country : String
  currency : String
  /-- the 1.x output line for the routed household, verbatim -/
  pit : Json
  charges : List Charge
  benefits : Int
  covered : List Oecd
  absent : List Absent
  notes : List String := []
  unsupported : List String := []
  /-- L057 (reviewer D10): the model's `inputNotes` for the line (printed under `"assumedInputs"` when not empty) -/
  assumed : List String := []
  /-- gross resources of the entity (household: 1.x gross + extra incomes + realised gains; company: profit) -/
  gross : Int := 0

namespace OutGlobal
def total (o : OutGlobal) : Int := isum (o.charges.map (·.due))
def totalOf (o : OutGlobal) (k : Oecd) : Int := isum ((o.charges.filter (·.oecd == k)).map (·.due))
def borneBy (o : OutGlobal) (b : Bearer) : Int := isum ((o.charges.filter (·.bearer == b)).map (·.due))
/-- Headings neither covered by a family nor cited as absent. -/
def notModelled (o : OutGlobal) : List Oecd :=
  Oecd.all.filter fun k => !(o.covered.contains k) && !(o.absent.any (·.oecd == k))
/-- Net position: gross income + benefits − every charge the entity bears itself (consumption taxes are inside the
prices the entity pays; employer charges are on top of its wages). -/
def net (o : OutGlobal) (gross : Int) : Int := gross + o.benefits - o.borneBy .entity
end OutGlobal

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The master equation for the whole entity: with every charge well formed, the total is the sum over charges of
`gross − credit`, i.e. of `schedule(relief(base)) − credit`. -/
theorem total_eq_master (o : OutGlobal) (h : ∀ c ∈ o.charges, c.WF) :
    o.total = isum (o.charges.map fun c => c.gross - c.credit) := by
  unfold OutGlobal.total
  congr 1
  apply List.map_congr_left
  intro c hc
  exact h c hc

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The headings' totals add up to the total when every charge is under one of `Oecd.all` (always). -/
theorem isum_filter_split (l : List Charge) (p : Charge → Bool) :
    isum (l.map (·.due)) = isum ((l.filter p).map (·.due)) + isum ((l.filter (fun c => !p c)).map (·.due)) := by
  induction l with
  | nil => simp [isum]
  | cons x xs ih =>
    by_cases hp : p x = true
    · simp [List.filter, hp, isum, ih]; omega
    · simp [List.filter, hp, isum, ih]; omega

/-- A company entity whose line gives no `"household"` (`parseGlobal`'s company branch fills in a placeholder
one-adult household, or a company built in Lean without `raw`). The 1.x PIT model has nobody to tax there, so its line
is not booked (kernel 2.2.0: before, a 1.x minimum tax such as CH's 24 CHF was charged to companies). A household
entity is never company-only (`ofCanon_companyOnly`); a company line that gives a household keeps its PIT. -/
def CanonGlobal.companyOnly (g : CanonGlobal) : Bool :=
  g.entity == .company && (match g.raw.getObjVal? TaxKernel.K.«household».name with | .ok _ => false | .error _ => true)
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem CanonGlobal.ofCanon_companyOnly (c : HouseholdLine) : (CanonGlobal.ofCanon c).companyOnly = false := rfl

/-! ## Unread withholding (kernel 2.3.0, R-FT2-1)

`Wht.charges` (`Capital`) books a charge for every payment abroad; with no matching rule it used to book **due 0 with
statute `noWhtRule`** ("no withholding rule"), and a model with no withholding family books nothing for a payment.
Both read as a computed 0, because heading 1200 is computed by the CIT. From 2.3.0 `computeGlobal`, for a company
entity:
* drops those placeholders (`Charge.unreadWht`: bearer withheld, statute `noWhtRule`, due 0; `WhtRead.kept`), and
* lists every payment abroad that no withheld charge computes (`WhtRead.unreadPayments`) in `unsupported`, after the
  model's own entries, as `"1200 withholding on payment <i> (<kind>) abroad: no rule read (grade C)"` (`1100` when the
  recipient is an individual: the heading its charge would have). That is the form the FT scorer reads as
  "not reached (grade C)" (`tests/tools/ft_common.ft_charge`).
A payment counts as computed when a withheld charge other than a placeholder carries its event `payment <i> (<kind>)`,
or when the withheld charges carry at least as many distinct events of its kind as there are payments of that kind (a
model that hands a filtered payment list to `Wht.charges` renumbers the events: CL). **A statutory zero is a rule**:
`rateBp := 0` with its citation (`WhtRule.zero`, `Wht.zeroOn`) books a covered 0 (`Wht.chargeOf_rule_kept`).
Totals never change (`WhtRead.kept_total`: every dropped charge is 0); household entities and companies without
payments abroad are untouched (`WhtRead.kept_household`, `WhtRead.unread_household`, `WhtRead.unread_noPayments`).
-/

/-- The statute `Wht.charges` gives a payment that no rule matches: a placeholder, not a computed 0. -/
def noWhtRule : String := "no withholding rule"

/-- L057 (reviewer D9 2026-12-12): the typed id of a withholding placeholder (`Wht.chargeOf` / `StateWht.chargeOf` for a
payment no rule matches). The placeholder was told by its statute text `noWhtRule`; the text stays as provenance. -/
def noWhtRuleId : ChargeId := ⟨"kernel.wht.noRule"⟩

/-- A withholding placeholder: bearer withheld, the placeholder id, due 0 (L057, reviewer D9: was `statute == noWhtRule`). -/
def Charge.unreadWht (c : Charge) : Bool := c.bearer == .withheld && c.isId noWhtRuleId && c.due == 0

namespace WhtRead

/-- The event `Wht.charges` gives the payment of (0-based) index `i`. -/
def event (i : Nat) (p : Payment) : String := s!"payment {i + 1} ({p.kind.name})"

/-- The events of the withheld charges that are not placeholders. -/
def events (cs : List Charge) : List String :=
  (cs.filter fun c => c.bearer == .withheld && !c.unreadWht).map (·.event)

/-- How many distinct events `payment … (<kind>)` those charges carry. -/
def kindEvents (cs : List Charge) (k : IncomeKind) : Nat :=
  ((events cs).filter fun e => e.startsWith "payment " && e.endsWith s!" ({k.name})").eraseDups.length

/-- Payment `p` (index `i`) is computed by some withheld charge. -/
def computed (co : Company) (cs : List Charge) (p : Payment) (i : Nat) : Bool :=
  (events cs).contains (event i p)
  || decide ((co.paymentsAbroad.filter (·.kind == p.kind)).length ≤ kindEvents cs p.kind)

/-- The payments abroad no withheld charge computes, with their index. -/
def unreadPayments (co : Company) (cs : List Charge) : List (Payment × Nat) :=
  co.paymentsAbroad.zipIdx.filter fun (p, i) => !computed co cs p i

/-- The `unsupported` entry of an unread payment (the scorer's grade-C form). -/
def line (p : Payment) (i : Nat) : String :=
  s!"{(if p.toCompany then Oecd.cit else Oecd.pit).code} withholding on payment {i + 1} ({p.kind.name}) abroad: no rule read (grade C)"

/-- The charges booked: a company entity's placeholders dropped. -/
def kept (g : CanonGlobal) (cs : List Charge) : List Charge :=
  if g.entity == .company then cs.filter (fun c => !c.unreadWht) else cs

/-- The entries added to `unsupported`: one per unread payment of a company entity. -/
def unread (g : CanonGlobal) (cs : List Charge) : List String :=
  if g.entity == .company then (unreadPayments g.company cs).map (fun (p, i) => line p i) else []
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem kept_household (g : CanonGlobal) (cs : List Charge) (h : (g.entity == .company) = false) :
    kept g cs = cs := by
  simp [kept, h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem unread_household (g : CanonGlobal) (cs : List Charge) (h : (g.entity == .company) = false) :
    unread g cs = [] := by
  simp [unread, h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem unread_noPayments (g : CanonGlobal) (cs : List Charge) (h : g.company.paymentsAbroad = []) :
    unread g cs = [] := by
  unfold unread unreadPayments
  split <;> simp [h]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- With no placeholder among the charges nothing is dropped. -/
theorem kept_of_none (g : CanonGlobal) (cs : List Charge) (h : ∀ c ∈ cs, c.unreadWht = false) : kept g cs = cs := by
  unfold kept
  split
  · exact List.filter_eq_self.mpr (fun c hc => by simp [h c hc])
  · rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Only placeholders are dropped: every other charge is kept. -/
theorem mem_kept (g : CanonGlobal) (cs : List Charge) (c : Charge) (hc : c ∈ cs) (hu : c.unreadWht = false) :
    c ∈ kept g cs := by
  unfold kept
  split
  · exact List.mem_filter.mpr ⟨hc, by simp [hu]⟩
  · exact hc
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem placeholder_due (c : Charge) (h : c.unreadWht = true) : c.due = 0 := by
  simp only [Charge.unreadWht, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Dropping placeholders never changes a total**: each of them is 0. -/
theorem kept_total (g : CanonGlobal) (cs : List Charge) :
    isum ((kept g cs).map (·.due)) = isum (cs.map (·.due)) := by
  unfold kept
  split
  · induction cs with
    | nil => rfl
    | cons c cs ih =>
      by_cases hc : c.unreadWht = true
      · simp [List.filter, hc, isum, ih, placeholder_due c hc]
      · simp only [Bool.not_eq_true] at hc
        simp [List.filter, hc, isum, ih]
  · rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A payment is listed only when no withheld charge other than a placeholder carries its event.** -/
theorem unread_sound (co : Company) (cs : List Charge) (p : Payment) (i : Nat)
    (h : (p, i) ∈ unreadPayments co cs) :
    ¬ ∃ c ∈ cs, (c.bearer == .withheld && !c.unreadWht) = true ∧ c.event = event i p := by
  rintro ⟨c, hc, hw, he⟩
  have hn := (List.mem_filter.mp h).2
  have hm : event i p ∈ events cs := List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, hw⟩, he⟩
  simp only [computed, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at hn
  have := hn.1
  simp [hm] at this

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Every listed payment is one of the entity's payments abroad. -/
theorem unread_mem (co : Company) (cs : List Charge) (p : Payment) (i : Nat) (h : (p, i) ∈ unreadPayments co cs) :
    (p, i) ∈ co.paymentsAbroad.zipIdx :=
  (List.mem_filter.mp h).1

end WhtRead

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The 1.x lines are never withholding placeholders. -/
theorem legacyCharges_unreadWht (j : Json) (c : Charge) (hc : c ∈ legacyCharges j) : c.unreadWht = false := by
  unfold Charge.unreadWht
  rw [legacyCharges_bearer j c hc]
  rfl

/-- The headings every model reports covered without a family: 1100 (the PIT line) and 2100 (its employee
contributions), unless the model cites the heading as not levied (L033, reviewer D3 2026-12-12: Monaco cited 1100 and
Hong Kong SAR 2100 as not levied while both were still reported covered). A family's own `covers` is not filtered:
a heading a family computes and a cited absence of it are a contradiction the model itself must resolve. -/
def defaultCovered (absent : List Absent) : List Oecd :=
  [Oecd.pit, .sscEmployee].filter fun k => !absent.any (·.oecd == k)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A default heading the model cites as not levied is not reported covered. -/
theorem defaultCovered_absent (absent : List Absent) (k : Oecd) (h : absent.any (·.oecd == k) = true) :
    k ∉ defaultCovered absent := by
  simp [defaultCovered, h]

namespace GlobalModel

def runFamilies (fs : List Family) (args : List String) (g : CanonGlobal) (init : List Charge) : List Charge :=
  fs.foldl (fun acc f => acc ++ f.run args g acc) init

/-- The PIT line's charges as booked for an entity: none for a company-only entity. -/
def pitChargesFor (m : GlobalModel) (g : CanonGlobal) (pj : Json) : List Charge :=
  if g.companyOnly then [] else m.pitCharges pj

/-- The charges before the withholding check of 2.3.0: the PIT line's charges (none for a company-only entity), then
every family. -/
def rawCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  runFamilies m.families args g (m.pitChargesFor g (m.pit args (m.route g)))

/-- **The master function**: the PIT line on the routed household, its lines as charges (not for a company-only
entity), then every family; for a company entity, withholding placeholders are dropped and the payments abroad no
charge computes are listed in `unsupported` as grade C (2.3.0, `WhtRead`). -/
def computeGlobal (m : GlobalModel) (args : List String) (g : CanonGlobal) : OutGlobal :=
  let pj := m.pit args (m.route g)
  let cs := runFamilies m.families args g (m.pitChargesFor g pj)
  { id := g.id, country := m.code, currency := m.currency, pit := pj,
    charges := WhtRead.kept g cs,
    benefits := if g.companyOnly then 0 else jInt pj TaxKernel.K.«benefits».name,
    covered := defaultCovered m.absent ++ m.families.flatMap (·.covers),
    absent := m.absent, notes := m.notes, gross := g.grossResources,
    unsupported := m.unsupported args g ++ WhtRead.unread g cs, assumed := m.inputNotes g }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem computeGlobal_charges (m : GlobalModel) (args : List String) (g : CanonGlobal) :
    (m.computeGlobal args g).charges = WhtRead.kept g (m.rawCharges args g) := rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem computeGlobal_unsupported (m : GlobalModel) (args : List String) (g : CanonGlobal) :
    (m.computeGlobal args g).unsupported = m.unsupported args g ++ WhtRead.unread g (m.rawCharges args g) := rfl

/-- Wrap a 1.x country: its model as the PIT, nothing else modelled yet. -/
def ofCountry (k : Country) : GlobalModel :=
  { code := k.code, name := k.name, currency := k.currency, year := k.year.toNat?.getD 0, yearLabel := if k.year.toNat?.isSome then none else some k.year,
    pit := fun args c => (k.computeWith args c).toJson }

/-- Wrap a 1.x model by the exe's own per-line function (input line → output line), for models whose `main` does
more than `countryMain` (IT PT BG CY GR print cents as decimal units; AU ES NL CZ PL SE run their own loop; the five
models not built on the kernel). The PIT re-reads the household's own input line (`HouseholdLine.raw`), so the 1.x line is
reproduced exactly (`ofLine_unchanged`). A route that changes the household must also change `raw` (`addToRaw`). -/
def ofLine (code name currency : String) (year : Nat) (line : List String → Json → Json) : GlobalModel :=
  { code, name, currency, year, pit := fun args c => line args c.raw }

/-- Add a family at the end. -/
def withFamily (m : GlobalModel) (f : Family) : GlobalModel := { m with families := m.families ++ [f] }

/-- The model's route returns the 1.x household for every 1.x entity. -/
def RouteConservative (m : GlobalModel) : Prop := ∀ c : HouseholdLine, m.route (CanonGlobal.ofCanon c) = c

/-- The model's PIT is the 1.x country's model. -/
def PitIs (m : GlobalModel) (k : Country) : Prop := ∀ args c, m.pit args c = (k.computeWith args c).toJson

end GlobalModel

open GlobalModel

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The adapter passes the household to the 1.x model untouched, for every entity. -/
theorem ofCountry_pit (k : Country) (args : List String) (g : CanonGlobal) :
    ((ofCountry k).computeGlobal args g).pit = (k.computeWith args g.household).toJson := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Every 1.x output is unchanged by the adapter**: on a 1.x household the global model's PIT line is the line the
1.x model prints. -/
theorem adapter_unchanged (k : Country) (args : List String) (c : HouseholdLine) :
    ((ofCountry k).computeGlobal args (CanonGlobal.ofCanon c)).pit = (k.computeWith args c).toJson := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The adapter adds no charge beyond the 1.x lines (for an entity with a household; kernel 2.2.0 added the
hypothesis: a company-only entity gets none, `computeGlobal_companyOnly`). -/
theorem adapter_charges (k : Country) (args : List String) (g : CanonGlobal) (h : g.companyOnly = false) :
    ((ofCountry k).computeGlobal args g).charges = legacyCharges (k.computeWith args g.household).toJson := by
  have e : (ofCountry k).rawCharges args g = legacyCharges (k.computeWith args g.household).toJson := by
    simp [rawCharges, ofCountry, pitChargesFor, runFamilies, h]
  rw [computeGlobal_charges, e]
  exact WhtRead.kept_of_none _ _ (fun c hc => legacyCharges_unreadWht _ c hc)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **The total is the total of the charges before the 2.3.0 withholding check** (only zero placeholders dropped). -/
theorem computeGlobal_total (m : GlobalModel) (args : List String) (g : CanonGlobal) :
    (m.computeGlobal args g).total = isum ((m.rawCharges args g).map (·.due)) :=
  WhtRead.kept_total g _

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- On every household entity the charges are the 1.x lines' charges, then the families (unchanged by 2.2.0 and
2.3.0; 2.3.0 narrowed the hypothesis from `companyOnly = false` to a household entity: a company line that gives a
household has its withholding placeholders dropped, `computeGlobal_withHousehold_charges`). -/
theorem computeGlobal_household_charges (m : GlobalModel) (args : List String) (g : CanonGlobal)
    (h : (g.entity == .company) = false) :
    (m.computeGlobal args g).charges = runFamilies m.families args g (m.pitCharges (m.pit args (m.route g))) := by
  have hc : g.companyOnly = false := by simp [CanonGlobal.companyOnly, h]
  rw [computeGlobal_charges, WhtRead.kept_household _ _ h]
  simp [rawCharges, pitChargesFor, hc]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem computeGlobal_household_unsupported (m : GlobalModel) (args : List String) (g : CanonGlobal)
    (h : (g.entity == .company) = false) : (m.computeGlobal args g).unsupported = m.unsupported args g := by
  rw [computeGlobal_unsupported, WhtRead.unread_household _ _ h, List.append_nil]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem computeGlobal_withHousehold_charges (m : GlobalModel) (args : List String) (g : CanonGlobal)
    (h : g.companyOnly = false) :
    (m.computeGlobal args g).charges
      = WhtRead.kept g (runFamilies m.families args g (m.pitCharges (m.pit args (m.route g)))) := by
  simp [computeGlobal_charges, rawCharges, pitChargesFor, h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem computeGlobal_household_benefits (m : GlobalModel) (args : List String) (g : CanonGlobal)
    (h : g.companyOnly = false) : (m.computeGlobal args g).benefits = jInt (m.pit args (m.route g)) "benefits" := by
  simp [computeGlobal, h]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A company-only entity bears no PIT charge**: only its families' charges, and no 1.x benefits. -/
theorem computeGlobal_companyOnly (m : GlobalModel) (args : List String) (g : CanonGlobal) (h : g.companyOnly = true) :
    (m.computeGlobal args g).charges = WhtRead.kept g (runFamilies m.families args g [])
      ∧ (m.computeGlobal args g).benefits = 0 := by
  constructor
  · simp [computeGlobal_charges, rawCharges, pitChargesFor, h]
  · simp [computeGlobal, h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem ofCanon_charges (m : GlobalModel) (args : List String) (c : HouseholdLine) :
    (m.computeGlobal args (CanonGlobal.ofCanon c)).charges
      = runFamilies m.families args (CanonGlobal.ofCanon c) (m.pitCharges (m.pit args (m.route (CanonGlobal.ofCanon c)))) :=
  computeGlobal_household_charges m args _ rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The line adapter reproduces the 1.x exe's line for every 1.x household. -/
theorem ofLine_unchanged (code name currency : String) (year : Nat) (line : List String → Json → Json) (args : List String)
    (c : HouseholdLine) : ((ofLine code name currency year line).computeGlobal args (CanonGlobal.ofCanon c)).pit
      = line args c.raw := rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem ofCountry_routeConservative (k : Country) : (ofCountry k).RouteConservative := fun _ => rfl
theorem ofCountry_pitIs (k : Country) : (ofCountry k).PitIs k := fun _ _ => rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Any model that keeps the 1.x PIT and a conservative route leaves every 1.x output unchanged. -/
theorem conservative_pit (m : GlobalModel) (k : Country) (hp : m.PitIs k) (hr : m.RouteConservative)
    (args : List String) (c : HouseholdLine) :
    (m.computeGlobal args (CanonGlobal.ofCanon c)).pit = (k.computeWith args c).toJson := by
  simp [computeGlobal, hr c, hp args c]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem runFamilies_append (fs : List Family) (f : Family) (args : List String) (g : CanonGlobal) (init : List Charge) :
    runFamilies (fs ++ [f]) args g init
      = runFamilies fs args g init ++ f.run args g (runFamilies fs args g init) := by
  simp [runFamilies, List.foldl_append]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Adding a family changes nothing computed before it**: the PIT line is the same, and the old charges are a prefix
of the new ones. -/
theorem withFamily_pit (m : GlobalModel) (f : Family) (args : List String) (g : CanonGlobal) :
    ((m.withFamily f).computeGlobal args g).pit = (m.computeGlobal args g).pit := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Before the 2.3.0 withholding check, a new family appends its charges and changes nothing computed before it. -/
theorem withFamily_rawCharges (m : GlobalModel) (f : Family) (args : List String) (g : CanonGlobal) :
    (m.withFamily f).rawCharges args g = m.rawCharges args g ++ f.run args g (m.rawCharges args g) := by
  simp [rawCharges, withFamily, runFamilies_append, pitChargesFor]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- On a household entity the booked charges are those (2.3.0 added the hypothesis; on a company entity the same
holds for `rawCharges`, and the booked charges are `WhtRead.kept` of them). -/
theorem withFamily_charges (m : GlobalModel) (f : Family) (args : List String) (g : CanonGlobal)
    (h : (g.entity == .company) = false) :
    ((m.withFamily f).computeGlobal args g).charges
      = (m.computeGlobal args g).charges ++ f.run args g (m.computeGlobal args g).charges := by
  simp only [computeGlobal_charges, WhtRead.kept_household _ _ h, withFamily_rawCharges]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem withFamily_routeConservative (m : GlobalModel) (f : Family) (h : m.RouteConservative) :
    (m.withFamily f).RouteConservative := h
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem withFamily_pitIs (m : GlobalModel) (f : Family) (k : Country) (h : m.PitIs k) : (m.withFamily f).PitIs k := h

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Total of a model with one more family = old total + the new family's charges. -/
theorem withFamily_total (m : GlobalModel) (f : Family) (args : List String) (g : CanonGlobal) :
    ((m.withFamily f).computeGlobal args g).total
      = (m.computeGlobal args g).total + isum ((f.run args g (m.rawCharges args g)).map (·.due)) := by
  simp only [computeGlobal_total, withFamily_rawCharges, List.map_append, isum_append]

/-! ## Routing detail into the 1.x household

A country's full 1100 model often routes a detail item into a 1.x field that its PIT model already taxes the right
way (DE: a § 23 EStG private sale of land is tariff income like rent; CL: rent is global complementario income). The
helper `addToHousehold` adds amounts; `route_add_zero` shows it is the identity when nothing is added, which is how a
country discharges `RouteConservative`. -/

structure HouseholdAdd where
  interest : Int := 0
  dividends : Int := 0
  capitalGains : Int := 0
  rentalIncome : Int := 0
  deriving Repr, Inhabited

def addToHousehold (c : HouseholdLine) (a : HouseholdAdd) : HouseholdLine :=
  { c with interest := c.interest + a.interest, dividends := c.dividends + a.dividends,
           capitalGains := c.capitalGains + a.capitalGains, rentalIncome := c.rentalIncome + a.rentalIncome }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem route_add_zero (c : HouseholdLine) : addToHousehold c {} = c := by
  cases c; simp [addToHousehold]

/-- `addToHousehold`, also written into the input line (`raw`) for models that re-read it (`ofLine`); a field is
rewritten only when something is added to it. -/
def addToRaw (c : HouseholdLine) (a : HouseholdAdd) : HouseholdLine :=
  let set (j : Json) (k : String) (v d : Int) : Json := if d = 0 then j else j.setObjVal! k (Lean.toJson (v + d))
  let r1 := set c.raw "interest" c.interest a.interest
  let r2 := set r1 "dividends" c.dividends a.dividends
  let r3 := set r2 "capitalGains" c.capitalGains a.capitalGains
  let r4 := set r3 "rentalIncome" c.rentalIncome a.rentalIncome
  { addToHousehold c a with raw := r4 }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem addToRaw_zero (c : HouseholdLine) : addToRaw c {} = c := by
  cases c; simp [addToRaw, addToHousehold]

/-- Income tax of a 1.x output line (income tax + surtaxes + local income tax, half up to units). -/
def jsonIncomeTax (j : Json) : Int := isum (((legacyCharges j).filter (·.oecd == .pit)).map (·.due))

/-- **Stacking a detail item on the 1.x PIT**: the tax on amounts routed into the household (a gain taxed at the
scale, an election's alternative) is the 1.x income tax with them less the 1.x income tax without them. -/
def stackedTax (pit : HouseholdLine → Int) (c : HouseholdLine) (add : HouseholdAdd) : Int := pit (addToRaw c add) - pit c
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem stackedTax_zero (pit : HouseholdLine → Int) (c : HouseholdLine) : stackedTax pit c {} = 0 := by
  simp [stackedTax, addToRaw_zero]

/-! ## Output line -/

def Charge.toJson (c : Charge) : Json :=
  Json.mkObj [("oecd", Json.str c.oecd.code), ("tax", Json.str c.tax), ("event", Json.str c.event),
    ("level", Json.str c.level.name), ("bearer", Json.str c.bearer.name), ("base", Lean.toJson c.base),
    ("relieved", Lean.toJson c.relieved), ("gross", Lean.toJson c.gross), ("credit", Lean.toJson c.credit),
    ("due", Lean.toJson c.due), ("statute", Json.str c.statute)]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D9): a charge's id is never printed: tagging leaves the output line unchanged. -/
theorem Charge.toJson_withIdOpt (c : Charge) (i : Option ChargeId) : (c.withIdOpt i).toJson = c.toJson := by
  cases i <;> rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D10): a charge's record index is never printed: tagging leaves the output line unchanged. -/
theorem Charge.toJson_record (c : Charge) (r : Option Nat) : ({ c with record := r }).toJson = c.toJson := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D10): a charge's transfer index is never printed. -/
theorem Charge.toJson_transfer (c : Charge) (t : Option Nat) : ({ c with transfer := t }).toJson = c.toJson := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D11): a charge's event tag is never printed. -/
theorem Charge.toJson_eventTag (c : Charge) (k : Option ChargeEvent) : ({ c with eventTag := k }).toJson = c.toJson := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D11): a charge's disposal index is never printed. -/
theorem Charge.toJson_disposal (c : Charge) (d : Option Nat) : ({ c with disposal := d }).toJson = c.toJson := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D21): the payment, purchase, asset and adult indices are never printed. -/
theorem Charge.toJson_indices (c : Charge) (p q a h : Option Nat) :
    ({ c with payment := p, purchase := q, asset := a, adult := h }).toJson = c.toJson := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D11): a tagged charge prints its tag's label as its event, and the typed test agrees with the tag:
producer and selector share the constructor, so no text is compared. -/
theorem charge_eventTag (oecd tax base relief schedule credit refundable event level bearer statute record) (k : ChargeEvent) :
    (charge oecd tax base relief schedule credit refundable event level bearer statute record (some k)).event = k.label
    ∧ (charge oecd tax base relief schedule credit refundable event level bearer statute record (some k)).isEvent k = true := by
  simp [charge, Charge.isEvent]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D11): as `charge_eventTag`, for `flatCharge`. -/
theorem flatCharge_eventTag (oecd tax amount event level bearer statute base record) (k : ChargeEvent) :
    (flatCharge oecd tax amount event level bearer statute base record (some k)).event = k.label
    ∧ (flatCharge oecd tax amount event level bearer statute base record (some k)).isEvent k = true := by
  simp [flatCharge, Charge.isEvent]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D11): the two kinds print different texts (a selector by tag and the former one by text agree). -/
theorem ChargeEvent.label_injective (a b : ChargeEvent) (h : a.label = b.label) : a = b := by
  cases a <;> cases b <;> simp only [ChargeEvent.label] at h
  all_goals first
    | rfl
    | exact absurd h (by decide)
    | exact absurd h.symm (Good.name_ne_basket _)
    | exact absurd h (Good.name_ne_basket _)
    | exact absurd h.symm (Good.name_ne_supplies _)
    | exact absurd h (Good.name_ne_supplies _)
    | exact absurd h.symm (Good.name_ne_householdRent _)
    | exact absurd h (Good.name_ne_householdRent _)
    | exact congrArg ChargeEvent.goods (Good.name_injective _ _ h)

def OutGlobal.toJson (o : OutGlobal) : Json :=
  let codes := Oecd.all.filter fun k => o.charges.any (·.oecd == k)
  Json.mkObj ([("id", Json.str o.id), ("country", Json.str o.country), ("currency", Json.str o.currency),
    ("schema", Json.str "global/2.0"), ("pit", o.pit),
    ("taxes", Json.arr (o.charges.map Charge.toJson).toArray),
    ("byOecd", Json.mkObj (codes.map fun k => (k.code, Lean.toJson (o.totalOf k)))),
    ("total", Lean.toJson o.total),
    ("borne", Json.mkObj [("entity", Lean.toJson (o.borneBy .entity)), ("employer", Lean.toJson (o.borneBy .employer)),
      ("consumer", Lean.toJson (o.borneBy .consumer)), ("withheld", Lean.toJson (o.borneBy .withheld))]),
    ("benefits", Lean.toJson o.benefits), ("gross", Lean.toJson o.gross), ("net", Lean.toJson (o.net o.gross)),
    ("covered", Json.arr ((Oecd.all.filter fun k => o.covered.contains k).map (Json.str ·.code)).toArray),
    ("notLevied", Json.arr (o.absent.map fun a => Json.mkObj [("oecd", Json.str a.oecd.code), ("why", Json.str a.why)]).toArray),
    ("notModelled", Json.arr (o.notModelled.map (Json.str ·.code)).toArray),
    ("notes", Json.arr (o.notes.map Json.str).toArray),
    ("unsupported", Json.arr (o.unsupported.map Json.str).toArray)]
    ++ (if o.assumed.isEmpty then [] else [("assumedInputs", Json.arr (o.assumed.map Json.str).toArray)]))

end TaxKernel.Global
