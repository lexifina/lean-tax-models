import TaxKernel.Schedule

/-!
# TaxKernel.Social: employee social contributions with floors, ceilings and caps

    Contribution.ticks c earnings
      = 0                                      if earnings < floor   (all-or-nothing entry threshold)
      = c.sched.ticks (min earnings ceiling)   otherwise             (ceiling < 0: none)

`sched` carries the rates by earnings band, so the UK's Class 1 primary contributions (8 % between the primary
threshold and the upper earnings limit, 2 % above) are `Schedule.ofList [(0,0),(12570,800),(50270,200)]` with no
ceiling, and Germany's pension contribution (9.3 % up to the Beitragsbemessungsgrenze) is
`{ sched := Schedule.flat 930, ceiling := 96600 }`. A floor below which nothing is due and above which the whole
earnings are charged is a **notch** (`Theorems.Social.floor_notch`): the scanners report it.

`Contribution.amount` rounds by `round`; `total` sums a list of contributions (pension, health, unemployment, …).
-/

namespace TaxKernel

/-- L057 (reviewer D13 2026-12-12): a contribution's typed identity. A rule that later picks one contribution of a model's
list ("the unemployment contribution is not due over 60") picks it by this id (`Contribution.isContrib`), never by
comparing the text of its `name`, which stays the printed label. The contribution's definition sets it
(`Contribution.withContribId`); a variant `{ c with ceiling := … }` keeps it. Never printed. -/
structure ContribId where
  name : String
  deriving Repr, DecidableEq, Inhabited, BEq, Hashable

structure Contribution where
  name : String := ""
  sched : Schedule
  /-- earnings below this: nothing at all -/
  floor : Int := 0
  /-- earnings above this are not counted; `Contribution.noCeiling` (−1): there is no ceiling (L061/L062: a marker,
  read only through `ceiling?`, never an amount) -/
  ceiling : Int := -1
  round : Rule := {}
  /-- L057 (reviewer D13): the typed identity later rules pick the contribution by (`none`: no rule picks it); not printed -/
  id : Option ContribId := none
  deriving Repr, Inhabited

namespace Contribution

/-- L057 (reviewer D13): the contribution tagged with `i` (its definition's identity). -/
def withContribId (c : Contribution) (i : ContribId) : Contribution := { c with id := some i }

/-- L057 (reviewer D13): `c` is contribution `d` or a variant of it (`{ d with ceiling := … }`): `c` carries `d`'s id. Never
true when `d` has no id, so an untagged contribution is never picked by accident. A typed test; no name is read. -/
def isContrib (c d : Contribution) : Bool :=
  match d.id with
  | some i => decide (c.id = some i)
  | none => false

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem isContrib_self (d : Contribution) (i : ContribId) :
    (d.withContribId i).isContrib (d.withContribId i) = true := by
  simp [isContrib, withContribId]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A variant with another ceiling, schedule, floor or rounding keeps the identity. -/
theorem isContrib_variant (c d : Contribution) (s : Schedule) (fl ce : Int) (r : Rule) :
    ({ c with sched := s, floor := fl, ceiling := ce, round := r }).isContrib d = c.isContrib d := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem isContrib_untagged (c d : Contribution) (h : d.id = none) : c.isContrib d = false := by
  simp [isContrib, h]

/-- "No ceiling" (L061/L062, reviewer D3 2026-12-12): the value a table writes for a contribution without a ceiling.
Any negative ceiling reads as no ceiling (`ceiling?`). -/
@[reducible] def noCeiling : Int := -1

/-- The ceiling as an option: `none` when there is none (a negative field, `noCeiling`). -/
def ceiling? (c : Contribution) : Option Int := if c.ceiling < 0 then none else some c.ceiling

def base (c : Contribution) (earn : Int) : Int := if c.ceiling < 0 then earn else min earn c.ceiling

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- `base` reads the marker by its sign and is the option view: no ceiling counts all earnings, a ceiling caps them;
the marker never enters arithmetic. -/
theorem base_ceiling? (c : Contribution) (earn : Int) :
    c.base earn = match c.ceiling? with | none => earn | some m => min earn m := by
  unfold base ceiling?; by_cases h : c.ceiling < 0 <;> simp [h]

def ticks (c : Contribution) (earn : Int) : Int :=
  if earn < c.floor then 0 else c.sched.ticks (c.base earn)

def amount (c : Contribution) (earn : Int) : Int := c.round.ofTicks (c.ticks earn)

/-- A flat rate up to a ceiling (most continental contributions). -/
def flatCapped (name : String) (rate ceiling : Int) : Contribution :=
  { name, sched := Schedule.flat rate, ceiling }

end Contribution

/-- Sum of the contributions in units. -/
def contributionsTotal (cs : List Contribution) (earn : Int) : Int :=
  cs.foldl (fun a c => a + c.amount earn) 0

/-- Named lines for the output's `detail`. -/
def contributionsDetail (cs : List Contribution) (earn : Int) : List (String × Int) :=
  cs.map fun c => (c.name, c.amount earn)

end TaxKernel
