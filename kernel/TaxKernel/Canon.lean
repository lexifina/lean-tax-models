import Lean.Data.Json
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# TaxKernel.HouseholdLine: the canonical household (copied from `cmp/compare/lean/Compare/Canon.lean`)

Copied unchanged in substance from the five-country comparison (namespace `Compare` → `TaxKernel`); one field
added: `raw`, the whole input object, so a country can read an extra field the harness sets (an election such as
`"jpDividends": "declared"`, a region) with `HouseholdLine.str?` / `HouseholdLine.int?`. The JSON readers (`numToInt`, `intField`, ...)
moved to `TaxKernel.JsonField` (2026-12-11); fields are read through the kind-checked `TaxKernel.KeyRead`.

`cmp/shared/CONTRACT.md` fixes one input line per household (JSON) and one output line per household and
country. This file reads the input into a Lean structure and writes the output object. Amounts are whole units of
the local currency (`Int`). A missing field reads as its default (0, no children, not married); a number with a
fraction is rounded half up to the unit.
-/

namespace TaxKernel
open Lean

/-- One adult of the canonical household. Amounts are whole units of the local currency for the tax year (annual
figures); a negative `selfEmployment` is a loss, a negative `wages` or `pension` is not checked (L054, audit D).
**Defaults are modelling assumptions, not law** (L017/L061, audit D 2026-12-11): an absent `age` reads as 40 (a
working-age adult: no age-based relief or pension rule applies), so a missing age cannot be told from a stated 40;
an absent amount reads as 0 (none of it). **Reported** (L018, reviewer D4 2026-12-12): every `--global` answer lists an
adult age that is absent or not a number (read as 40), negative (read as 0) or above 130 (computed as given) in
`"assumedInputs"` (`TaxKernel.Global.assumedInputs`, theorem `absent_adult_age_reported`). -/
structure Adult where
  age : Nat := 40
  wages : Int := 0
  selfEmployment : Int := 0
  pension : Int := 0
  deriving Repr, Inhabited

/-- One child of the household. **An absent `age` reads as 0** (a newborn: every under-N test holds), a modelling
assumption, not law (L017, audit D 2026-12-11). **Reported** (L018, reviewer D4 2026-12-12): every `--global` answer
lists an absent child age in `"assumedInputs"` (theorem `absent_child_age_reported`). -/
structure Child where
  age : Nat := 0
  deriving Repr, Inhabited

/-- One household input line as the kernel parses it: at most two adults and the income kinds below; everything
else stays in `raw`. Renamed from `Canon` ("the canonical household", L067, reviewer D3 2026-12-12): the name claimed a
canonical, complete household while the type holds at most two adults and the amounts below. Amounts are annual, whole units of the local currency. Not enforced by the type
(audit D 2026-12-11, L054/L066): `married` with one adult, and `raw` disagreeing with the parsed fields, are
representable (`parseCanon` only rejects 0 or more than 2 adults); an absent `year` reads as 2025 (LineGuard
answers a line with no year and no date as a 2025 line; every `--global` answer then says so in `"assumedInputs"`,
reviewer D4 2026-12-12). The year is any `Nat` here; what constrains it is the dated model (L012, reviewer D4): a year with
no model of its own (`DatedModel`: the 2025 base and its `YearPlan`s) computes nothing, and the answer lists every
heading in `"notModelled"`. -/
structure HouseholdLine where
  id : String
  year : Nat := 2025
  adults : List Adult := [{}]
  married : Bool := false
  children : List Child := []
  interest : Int := 0
  dividends : Int := 0
  capitalGains : Int := 0
  rentalIncome : Int := 0
  charitable : Int := 0
  pensionContributions : Int := 0
  /-- the whole input object (for extra fields: elections, region) -/
  raw : Json := Json.null
  deriving Inhabited

/-- The former name of `HouseholdLine`, kept only so that models not yet renamed (their country locked by another
agent on 12 Dec) still build; every other use was renamed. -/
@[deprecated HouseholdLine (since := "2026-12-12")] abbrev Canon := HouseholdLine

def parseAdult (j : Json) : Adult :=
  { age := TaxKernel.K.«age».nat j 40, wages := TaxKernel.K.«wages».int j, selfEmployment := TaxKernel.K.«selfEmployment».int j,
    pension := TaxKernel.K.«pension».int j }

def parseCanon (j : Json) : Except String HouseholdLine := do
  let id ← match j.getObjVal? TaxKernel.K.«id».name with
    | .ok (.str s) => pure s
    | .ok (.num n) => pure (toString (numToInt n))
    | _ => throw "missing id"
  let adults := (TaxKernel.K.«adults».arr j).toList.map parseAdult
  if adults.isEmpty || adults.length > 2 then throw s!"{id}: 1 or 2 adults required"
  pure { id, year := TaxKernel.K.«year».nat j 2025, adults, married := TaxKernel.K.«married».bool j,
         children := (TaxKernel.K.«children».arr j).toList.map fun c => { age := TaxKernel.K.«age».nat c },
         interest := TaxKernel.K.«interest».int j, dividends := TaxKernel.K.«dividends».int j,
         capitalGains := TaxKernel.K.«capitalGains».int j, rentalIncome := TaxKernel.K.«rentalIncome».int j,
         charitable := TaxKernel.K.«charitable».int j, pensionContributions := TaxKernel.K.«pensionContributions».int j, raw := j }

-- provenance: property (a property of the parser for all inputs; not a check of the law's figures)
/-- Every line `parseCanon` accepts has one or two adults (L054/L067, reviewer D3 2026-12-12): the restriction the name
`HouseholdLine` and its docstring state is enforced by the parser, not by the type. `married` with one adult, ages and
years out of range are still representable (L066/L012: not enforced, a line is computed as given; an age above 130 is
reported in `"assumedInputs"`, `TaxKernel.Global.age_above_max_reported`, reviewer D4 2026-12-12). -/
theorem parseCanon_adults (j : Json) (h : HouseholdLine) (hp : parseCanon j = .ok h) :
    1 ≤ h.adults.length ∧ h.adults.length ≤ 2 := by
  unfold parseCanon at hp
  simp only [bind, Except.bind, pure, Except.pure] at hp
  split at hp
  all_goals (try contradiction)
  all_goals
    split at hp
    · contradiction
    · injection hp with hp
      subst hp
      simp_all [Nat.one_le_iff_ne_zero, Array.size_eq_zero_iff]

/-- Gross income in the sense of the contract: earnings, pensions and investment and rental income. -/
def HouseholdLine.gross (c : HouseholdLine) : Int :=
  c.adults.foldl (fun a p => a + p.wages + p.selfEmployment + p.pension) 0
    + c.interest + c.dividends + c.capitalGains + c.rentalIncome

/-- An extra string field of the input (`none` if absent). -/
def HouseholdLine.str? (c : HouseholdLine) (k : String) : Option String :=
  match c.raw.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

/-- An extra numeric field of the input (`none` if absent). -/
def HouseholdLine.int? (c : HouseholdLine) (k : String) : Option Int :=
  match c.raw.getObjVal? k with
  | .ok (.num n) => some (numToInt n)
  | _ => none

/-- An extra boolean field of the input (`none` if absent). -/
def HouseholdLine.bool? (c : HouseholdLine) (k : String) : Option Bool :=
  match c.raw.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

/-- The first adult (there is always one) and the second, if any. -/
def HouseholdLine.adult1 (c : HouseholdLine) : Adult := c.adults.headD {}
def HouseholdLine.adult2? (c : HouseholdLine) : Option Adult := c.adults[1]?
def HouseholdLine.isCouple (c : HouseholdLine) : Bool := c.adults.length == 2
def HouseholdLine.nChildren (c : HouseholdLine) : Nat := c.children.length
/-- Children under `age` (strictly). -/
def HouseholdLine.childrenUnder (c : HouseholdLine) (age : Nat) : Nat := (c.children.filter (·.age < age)).length
/-- Earnings of one adult: wages + self-employment. -/
def Adult.earnings (a : Adult) : Int := a.wages + a.selfEmployment
/-- The household's investment income (interest + dividends + capital gains). -/
def HouseholdLine.investment (c : HouseholdLine) : Int := c.interest + c.dividends + c.capitalGains

/-- Split a household total between two returns: the first gets the odd unit. -/
def half1 (x : Int) : Int := x - x / 2
def half2 (x : Int) : Int := x / 2

/-- One output line (contract): the figures every country reports. -/
structure Out where
  id : String
  country : String
  currency : String
  incomeTax : Int
  surtaxes : List (String × Int)
  localIncomeTax : Int
  employeeSocial : Int
  benefits : Int
  detail : List (String × Json)
  unsupported : List String

def Out.net (o : Out) (gross : Int) : Int :=
  gross - o.incomeTax - o.surtaxes.foldl (fun a p => a + p.2) 0 - o.localIncomeTax - o.employeeSocial + o.benefits

def Out.toJson (o : Out) : Json :=
  Json.mkObj [("id", Json.str o.id), ("country", Json.str o.country), ("currency", Json.str o.currency),
    ("incomeTax", Lean.toJson o.incomeTax),
    ("surtaxes", Json.mkObj (o.surtaxes.map fun (k, v) => (k, Lean.toJson v))),
    ("localIncomeTax", Lean.toJson o.localIncomeTax), ("employeeSocial", Lean.toJson o.employeeSocial),
    ("benefits", Lean.toJson o.benefits), ("detail", Json.mkObj o.detail),
    ("unsupported", Json.arr (o.unsupported.map Json.str).toArray)]

end TaxKernel
