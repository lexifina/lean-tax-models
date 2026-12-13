import TaxKernel.Global.Transfers

/-!
# TaxKernel.Global.Consumption (2.0.0): VAT/GST (OECD 5111) and excises (5121), employer side and payroll (2200, 3000)

**VAT on a consumption basket.** Household spending is given tax-inclusive. The VAT inside an amount `p` at rate `r`
is `p × r / (1 + r)`; excises are inside the price too, and VAT is charged on the price including the excise (tax on
tax), so `embedded` of the full price is right for both. `Vat.basket` sums over the basket; each good's rate class
comes from the statute's annex (`classOf`).

**VAT on a business (transaction level).** Output VAT on taxable supplies (exports zero-rated), input VAT deductible
in the proportion of taxable (incl. zero-rated) to total supplies when some supplies are exempt (pro rata, EU VAT
Directive art. 173-174), nothing due at or below the registration/small-business threshold:

    net VAT = 0                                         if turnover ≤ threshold
            = Σ output − Σ input × pro-rata             otherwise          (negative: a refund)

**Input VAT by use (2.22.0).** The sum above is the rule for inputs used for both kinds of supply. An input tagged
`"use": "taxable"` (used wholly for supplies with a right of deduction) is deducted in full, one tagged `"exempt"`
(wholly for exempt supplies) not at all, and a `"mixed"` or untagged input by the pro rata (EU VAT Directive arts 168,
173 (1); CZ zákon 235/2004 Sb. § 72 (8), § 75 (1), § 76 (1)-(2); UK VATA 1994 s. 26 (1)-(3)):

    deductible = Σ input(taxable) + Σ input(mixed) × pro-rata

Per model (defaults = the rule before 2.22.0): `attributeInputs := false` (one pro rata over every input, whatever its
use), `proRataStepBp` (pro rata rounded up to a multiple: 100 = whole percent, Directive art. 175 (1), CZ § 76 (3), UK
VAT Regulations 1995 reg. 101 (5) (a)), `proRataFullFromBp` (a pro rata at or above it counts as 100 %, CZ § 76 (5):
9500), `deMinimis` / `deMinimisShareBp` (all input VAT deductible when the part not deductible is at most that annual
amount and that share of all input VAT; UK reg. 106 (1): £625 a month on average and one half). `Vat.net_untagged`:
with no input tagged and the defaults, `net` is `netPooled` (the rule before 2.22.0) on every company. Off switch
(no rebuild): `VAT_INPUT_USE=0` (or `off`) or the file `global/household/TOOLING/VAT_INPUT_USE_OFF` makes
every `--global` loop read every input as `"mixed"` (`LineGuard.inputUseLine`).

**Excises.** Per good: a specific duty per unit (num/den money per canonical unit; or per unit of pure alcohol), an
ad valorem share of the retail price, and a minimum per unit (EU cigarettes, Directive 2011/64/EU art. 7-8); the
duty is the larger of (specific + ad valorem) and the minimum.

**Employer side and payroll.** Employer social contributions on each adult's wages are 1.x `Contribution`s booked
under 2200 with bearer `employer`; payroll taxes on the employer's wage bill with a threshold (allowance or
all-or-nothing) under 3000.

Theorems: `embedded_le`, `embedded_nonneg`, `Vat.net_below_threshold`, `Vat.net_untagged`, `Vat.usedFor_nil_of_mixed`,
`Vat.usedFor_mixed_of_mixed`, `ExciseRate.duty_ge_min`,
`ExciseRate.duty_ge_mixed`, `PayrollTax.ticks_nonneg`.
-/

namespace TaxKernel.Global
open TaxKernel

inductive RateClass where
  | standard | reduced | reduced2 | superReduced | zero | exempt
  deriving Repr, DecidableEq, Inhabited, BEq

structure Vat where
  name : String := "VAT"
  standard : Int
  /-- `reduced`, `reduced2`, `superReduced`: further rate classes (bp) chosen by `classOf`. Despite the names a class
  may hold a rate above `standard` (an increased rate: HN 18 %, JM 25 %, PA 10/15 %, SR 25 %); `Vat.wf` does not
  order them (L067, reviewer D2). -/
  reduced : Int := 0
  reduced2 : Int := 0
  superReduced : Int := 0
  classOf : Good → RateClass := fun _ => .standard
  /-- turnover at or below which a business is not liable (0: none, except that a business with no turnover is not
  liable; -1: none at all, every business is liable) -/
  threshold : Int := 0
  round : Rule := {}
  /-- 2.22.0: input VAT attributed by `Supply.inputUse` (Directive arts 168, 173 (1)); `false`: one pro rata over every
  input, whatever its use (the rule before 2.22.0) -/
  attributeInputs : Bool := true
  /-- 2.22.0: the pro rata rounded up to a multiple of this many bp (100: the next whole percent, Directive art. 175 (1),
  CZ § 76 (3), UK reg. 101 (5) (a)); 1 or less: to the bp (before 2.22.0) -/
  proRataStepBp : Int := 1
  /-- 2.22.0: a pro rata at or above this (bp) counts as 100 % (CZ § 76 (5): 9500); 0: none -/
  proRataFullFromBp : Int := 0
  /-- 2.22.0: de minimis, annual amount (Directive art. 173 (2) (e); UK reg. 106 (1): £625 a month): when the input VAT
  not deductible is at most this and at most `deMinimisShareBp` of all input VAT, all of it is deductible; 0: none -/
  deMinimis : Int := 0
  deMinimisShareBp : Int := 5000
  /-- L057 (reviewer D17 2026-12-12): the typed id of the charges this regime makes (`basketCharge`, `businessCharge` set
  it); a rule that later picks them tests `isId`, never the `name` text, which stays the printed tax. `none`: no rule
  picks them. Not printed. -/
  chargeId : Option ChargeId := none

namespace Vat
def rate (v : Vat) : RateClass → Int
  | .standard => v.standard | .reduced => v.reduced | .reduced2 => v.reduced2
  | .superReduced => v.superReduced | .zero => 0 | .exempt => 0

def rateOf (v : Vat) (g : Good) : Int := v.rate (v.classOf g)

/-- VAT inside a tax-inclusive amount. -/
def embedded (v : Vat) (s : Spend) : Int :=
  let r := v.rateOf s.good
  divR .down (pos s.amount * r) (BP + r)

def basket (v : Vat) (xs : List Spend) : Int := isum (xs.map v.embedded)

def basketCharge (v : Vat) (xs : List Spend) (statute : String) : Charge :=
  charge .vat v.name (isum (xs.map (·.amount))) id (fun _ => v.basket xs) (eventTag := some .basket) (bearer := .consumer)
    (statute := statute) (chargeId := v.chargeId)

def outputTax (v : Vat) (sales : List Supply) : Int :=
  isum (sales.map fun s => if s.exported then 0 else divR .down (v.rateOf s.good * s.net) BP)

def inputTax (v : Vat) (inputs : List Supply) : Int := isum (inputs.map fun s => divR .down (v.rateOf s.good * s.net) BP)

/-- Deductible share of input VAT, bp: (taxable + zero-rated + exported supplies) / all supplies. -/
def proRataBp (v : Vat) (sales : List Supply) : Int :=
  let total := isum (sales.map (·.net))
  let taxable := isum ((sales.filter fun s => s.exported || v.classOf s.good != .exempt).map (·.net))
  if total ≤ 0 then BP else divR .up (BP * taxable) total

/-- 2.22.0: the inputs tagged with one use. -/
def usedFor (u : InputUse) (xs : List Supply) : List Supply := xs.filter fun s => s.inputUse == u

/-- 2.22.0: the pro rata of the law: `proRataBp` rounded up to a multiple of `proRataStepBp` (at most 100 %), and
100 % from `proRataFullFromBp`. With the defaults it is `proRataBp`. -/
def proRataLawBp (v : Vat) (sales : List Supply) : Int :=
  let p := v.proRataBp sales
  let s := if v.proRataStepBp ≤ 1 then p else min BP (v.proRataStepBp * divR .up p v.proRataStepBp)
  if 0 < v.proRataFullFromBp && v.proRataFullFromBp ≤ s then BP else s

/-- 2.22.0: input VAT deductible: inputs used wholly for taxable supplies in full, wholly for exempt supplies not at
all, mixed (and untagged) inputs by the pro rata; with `attributeInputs := false`, every input by the pro rata. -/
def deductible (v : Vat) (co : Company) : Int :=
  let pr := v.proRataLawBp co.sales
  if !v.attributeInputs then divR .down (v.inputTax co.inputs * pr) BP
  else
    let t := v.inputTax (usedFor .taxable co.inputs)
    let e := v.inputTax (usedFor .exempt co.inputs)
    let m := v.inputTax (usedFor .mixed co.inputs)
    let d := t + divR .down (m * pr) BP
    let all := t + e + m
    if 0 < v.deMinimis && all - d ≤ v.deMinimis && (all - d) * BP ≤ v.deMinimisShareBp * all then all else d

/-- The rule before 2.22.0: one pro rata over every input. -/
def netPooled (v : Vat) (co : Company) : Int :=
  if co.turnover ≤ v.threshold then 0
  else v.outputTax co.sales - divR .down (v.inputTax co.inputs * v.proRataBp co.sales) BP

def net (v : Vat) (co : Company) : Int :=
  if co.turnover ≤ v.threshold then 0
  else v.outputTax co.sales - v.deductible co

def businessCharge (v : Vat) (co : Company) (statute : String) : Charge :=
  charge .vat v.name (isum (co.sales.map (·.net))) id (fun _ => v.net co) (eventTag := some .supplies) (bearer := .consumer)
    (statute := statute) (chargeId := v.chargeId)
end Vat
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem embedded_nonneg (v : Vat) (s : Spend) (hr : 0 ≤ v.rateOf s.good) : 0 ≤ v.embedded s := by
  unfold Vat.embedded
  have := Int.mul_nonneg (pos_nonneg s.amount) hr
  simp only [divR, BP]
  exact Int.ediv_nonneg this (by omega)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The VAT inside an amount never exceeds the amount. -/
theorem embedded_le (v : Vat) (s : Spend) (hr : 0 ≤ v.rateOf s.good) : v.embedded s ≤ pos s.amount := by
  unfold Vat.embedded
  simp only [divR, BP]
  have hp := pos_nonneg s.amount
  have h1 : pos s.amount * v.rateOf s.good ≤ pos s.amount * (10000 + v.rateOf s.good) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hp
  apply Int.ediv_le_of_le_mul (by omega)
  exact h1
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem Vat.net_below_threshold (v : Vat) (co : Company) (h : co.turnover ≤ v.threshold) : v.net co = 0 := by
  unfold Vat.net; simp [h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem Vat.usedFor_nil_of_mixed {u : InputUse} (hu : u ≠ .mixed) {xs : List Supply}
    (h : ∀ s ∈ xs, s.inputUse = .mixed) : Vat.usedFor u xs = [] := by
  unfold Vat.usedFor
  rw [List.filter_eq_nil_iff]
  intro s hs
  rw [h s hs]
  cases u <;> simp_all <;> decide
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem Vat.usedFor_mixed_of_mixed {xs : List Supply} (h : ∀ s ∈ xs, s.inputUse = .mixed) :
    Vat.usedFor .mixed xs = xs := by
  unfold Vat.usedFor
  rw [List.filter_eq_self]
  intro s hs
  rw [h s hs]
  decide

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- 2.22.0 changes nothing for a company whose inputs carry no use (every input `mixed`), when the model keeps the
default pro rata and no de minimis: `net` is the rule before 2.22.0, on every company. -/
theorem Vat.net_untagged (v : Vat) (co : Company) (h : ∀ s ∈ co.inputs, s.inputUse = .mixed)
    (hs : v.proRataStepBp ≤ 1) (hf : v.proRataFullFromBp = 0) (hd : v.deMinimis = 0) :
    v.net co = v.netPooled co := by
  have hp : v.proRataLawBp co.sales = v.proRataBp co.sales := by
    unfold Vat.proRataLawBp
    simp [hs, hf]
  have hT : Vat.usedFor .taxable co.inputs = [] := Vat.usedFor_nil_of_mixed (by decide) h
  have hE : Vat.usedFor .exempt co.inputs = [] := Vat.usedFor_nil_of_mixed (by decide) h
  have hM : Vat.usedFor .mixed co.inputs = co.inputs := Vat.usedFor_mixed_of_mixed h
  unfold Vat.net Vat.netPooled Vat.deductible
  simp only [hp, hT, hE, hM, hd]
  by_cases hA : v.attributeInputs <;> simp [hA, Vat.inputTax, isum]

/-! ## Excises -/

structure ExciseRate where
  good : Good
  name : String := "excise"
  /-- specific duty: `perUnitNum / perUnitDen` money units per canonical unit -/
  perUnitNum : Int := 0
  perUnitDen : Int := 1
  /-- the specific duty is per unit of pure alcohol (quantity × strength) -/
  onPureAlcohol : Bool := false
  adValoremBp : Int := 0
  /-- minimum duty per canonical unit, `minNum / minDen` -/
  minNum : Int := 0
  minDen : Int := 1
  statute : String := ""
  /-- L057 (reviewer D13 2026-12-12): the typed id of the charges this rate makes (`Excise.charges` sets it); a rule that later
  picks them tests `isId`, never the `name` text, which stays the printed tax. `none`: no rule picks them. Not printed. -/
  chargeId : Option ChargeId := none
  deriving Repr, Inhabited

namespace ExciseRate
def units (e : ExciseRate) (s : Spend) : Int := if e.onPureAlcohol then divR .down (s.quantity * s.abvBp) BP else s.quantity
def specific (e : ExciseRate) (s : Spend) : Int := divR .down (e.units s * e.perUnitNum) (e.perUnitDen * 1000)
def adValorem (e : ExciseRate) (s : Spend) : Int := divR .down (e.adValoremBp * pos s.amount) BP
def minimum (e : ExciseRate) (s : Spend) : Int := divR .down (s.quantity * e.minNum) (e.minDen * 1000)
def duty (e : ExciseRate) (s : Spend) : Int := max (e.specific s + e.adValorem s) (e.minimum s)
end ExciseRate

structure Excise where
  rates : List ExciseRate

def Excise.rateFor (x : Excise) (g : Good) : Option ExciseRate := x.rates.find? (·.good == g)

def Excise.duty (x : Excise) (s : Spend) : Int := match x.rateFor s.good with | some e => e.duty s | none => 0

def Excise.charges (x : Excise) (xs : List Spend) : List Charge :=
  (xs.filter fun s => (x.rateFor s.good).isSome).map fun s =>
    let e := (x.rateFor s.good).getD { good := s.good }
    charge .excise e.name s.quantity id (fun _ => e.duty s) (eventTag := some (.goods s.good)) (bearer := .consumer)
      (statute := e.statute) (chargeId := e.chargeId)
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem ExciseRate.duty_ge_min (e : ExciseRate) (s : Spend) : e.minimum s ≤ e.duty s := by
  unfold ExciseRate.duty; omega
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem ExciseRate.duty_ge_mixed (e : ExciseRate) (s : Spend) : e.specific s + e.adValorem s ≤ e.duty s := by
  unfold ExciseRate.duty; omega

/-! ## Employer side and payroll -/

/-- Employer contributions on each adult's wages (2200, borne by the employer). -/
def employerCharges (cs : List Contribution) (wages : List Int) (statute : String) : List Charge :=
  (wages.zipIdx.flatMap fun (w, i) => cs.map fun c =>
    charge .sscEmployer c.name w id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
      (bearer := .employer) (statute := statute))

structure PayrollTax where
  name : String := "payroll tax"
  rateBp : Int
  threshold : Int := 0
  /-- `true`: the threshold is deducted (an allowance); `false`: nothing below it, the whole bill above it -/
  deduct : Bool := true
  round : Rule := {}
  deriving Repr, Inhabited

def PayrollTax.ticks (p : PayrollTax) (bill : Int) : Int :=
  p.rateBp * (if p.deduct then pos (bill - p.threshold) else if bill ≤ p.threshold then 0 else pos bill)

def PayrollTax.amount (p : PayrollTax) (bill : Int) : Int := p.round.ofTicks (p.ticks bill)
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem PayrollTax.ticks_nonneg (p : PayrollTax) (bill : Int) (hr : 0 ≤ p.rateBp) : 0 ≤ p.ticks bill := by
  unfold PayrollTax.ticks
  apply Int.mul_nonneg hr
  split
  · exact pos_nonneg _
  · split
    · omega
    · exact pos_nonneg _

end TaxKernel.Global
