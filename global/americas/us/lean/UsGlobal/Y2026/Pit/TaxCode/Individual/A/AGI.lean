import UsGlobal.Y2026.Pit.TaxCode.Individual.A.SocialSecurity
import UsGlobal.Y2026.Pit.TaxCode.Individual.A.Adjustments

/-!
# §61 gross income, §62 adjusted gross income, and §1411 net investment income tax

## The §86 / §219 / §221 circularity, and how it is resolved here

Three provisions each read a "modified adjusted gross income" that depends on the others:

* §86(b)(2): AGI "determined without regard to this section and sections ... 221 ..." — so *with* the §219 IRA
  deduction.
* §219(g)(3)(A): AGI "after application of sections 86 and 469" and "without regard to ... 221 ... or the deduction
  allowable under this section".
* §221(b)(2)(C): AGI "without regard to this section" and "after application of sections 86, 135, 137, 219, and 469".

§221 is downstream of both others and causes no loop. §86 and §219 read each other. Pub 590-A (2025) Appendix B
(Worksheets 1–3) and Pub 915 (2025) resolve it in sequence, which is what `agiSteps` does:

1. `ss0`: taxable benefits figured with *no* IRA deduction (Pub 590-A Appendix B Worksheet 1, lines 1–17).
2. `ira`: the IRA deduction with `magi219 = base + ss0` (Worksheet 1 line 19 → Worksheet 2).
3. `ss`: taxable benefits again, now with the IRA deduction subtracted (Worksheet 3) — this is the §86 amount.
4. `sli`: student loan interest with `magi221 = base + ss − ira` (Pub 970 Worksheet 4-1).
5. `agi = base + ss − ira − sli`.

This is the reading in which "without regard to the deduction allowable under this section" in §219(g)(3)(A)(ii) also
governs the §86 computation that (i) applies. Under the other reading — §219's MAGI uses the *final* §86 amount, so the
IRA deduction is a fixed point of `iraMap` — the fixed point need not be unique (`ira_two_fixed_points`), the IRS
sequence's answer need not be one (`worksheet_not_fixed_point`), but every fixed point is at least the IRS answer
(`worksheet_ira_le_every_fixed_point`). See FINDINGS.md.
-/

namespace TaxCode26.Individual.A
open TaxCode26.Individual

/-! ## §61 gross income and §62(a)(3) capital losses -/

/-- Net capital gain or loss line (Form 1040 line 7): a net loss is allowed only up to $3,000 ($1,500 married filing
separately) by §1211(b). -/
def capitalGainLine (h : Household) : Int :=
  let n := h.shortTermGains + h.longTermGains
  if 0 ≤ n then n else max n (if h.filing == .mfs then -1500 else -3000)

/-- §61(a) gross income except social security, from the items `Household` carries: compensation (a)(1) (`wages`),
business income (a)(2) (`seIncome`, already net of the business's own deductions), gains (a)(3), interest (a)(4),
dividends (a)(7), pensions and IRA distributions (a)(8),(10) (taxable amounts), unemployment compensation (§85), and
other income. Tax-exempt interest is excluded (§103). -/
def grossIncomeExceptSS (h : Household) : Int :=
  h.wages + h.seIncome + h.taxableInterest + h.ordinaryDividends + max 0 (capitalGainLine h) +
    h.iraDistributions + h.pensions + h.unemployment + h.otherIncome

/-- §62(a)(3) "losses from sale or exchange of property", as limited by §1211(b). -/
def capitalLossDeduction (h : Household) : Int := max 0 (- capitalGainLine h)

/-- The §62 adjustments that depend on no MAGI: §62(a)(2)(D) educator expenses, §62(a)(1) with §164(f) one-half of
self-employment tax, §62(a)(19) HSA, §62(a)(3) capital loss. -/
def fixedAdjustments (h : Household) : Int :=
  educatorDeduction h + halfSeTax h + hsaDeduction h + capitalLossDeduction h

/-- AGI before social security, the IRA deduction and student loan interest. -/
def agiBase (h : Household) : Int := grossIncomeExceptSS h - fixedAdjustments h

/-- The steps of the AGI computation (see the module docstring). -/
structure AgiSteps where
  base : Int
  ss0 : Int        -- §86 amount ignoring §219
  magi219 : Int    -- §219(g)(3)(A)
  ira : Int
  ss : Int         -- §86 amount
  magi221 : Int    -- §221(b)(2)(C)
  sli : Int
  agi : Int
  deriving Repr

def agiSteps (h : Household) (livedApart : Bool := false) : AgiSteps :=
  let base := agiBase h
  let ss0 := taxableSocialSecurityGiven h livedApart base
  let magi219 := base + ss0
  let ira := iraDeduction h magi219 livedApart
  let ss := taxableSocialSecurityGiven h livedApart (base - ira)
  let magi221 := base + ss - ira
  let sli := studentLoanDeduction h magi221
  { base, ss0, magi219, ira, ss, magi221, sli, agi := magi221 - sli }

/-- §86: the taxable part of social security benefits (Form 1040 line 6b). -/
def taxableSocialSecurity (h : Household) (livedApart : Bool := false) : Int := (agiSteps h livedApart).ss

/-- §62(a): adjusted gross income (Form 1040 line 11). -/
def agi (h : Household) (livedApart : Bool := false) : Int := (agiSteps h livedApart).agi

/-- §61 gross income including the §86 amount. -/
def grossIncome (h : Household) (livedApart : Bool := false) : Int :=
  grossIncomeExceptSS h + taxableSocialSecurity h livedApart

/-- The exposed IRA deduction given §219 MAGI. -/
def iraDeductionOf (h : Household) (magiBeforeIra : Int) : Int := iraDeduction h magiBeforeIra

/-- The exposed student loan deduction given §221 MAGI. -/
def studentLoanDeductionOf (h : Household) (magi : Int) : Int := studentLoanDeduction h magi

/-! ## The circularity -/

/-- The "simultaneous" reading of §219(g)(3)(A)(i): the IRA deduction `x` must equal the deduction computed from a
MAGI that includes the §86 amount figured *with* `x` subtracted. -/
def iraMap (h : Household) (livedApart : Bool) (x : Int) : Int :=
  iraDeduction h (agiBase h + taxableSocialSecurityGiven h livedApart (agiBase h - x)) livedApart

/-! ## §1411 net investment income tax -/

/-- §1411(b): $250,000 for a joint return "or a surviving spouse (as defined in section 2(a))"; $125,000 married
filing separately; $200,000 otherwise. Not indexed. -/
def niitThreshold : Filing → Int
  | .mfj => 250000
  | .qss => 250000
  | .mfs => 125000
  | _ => 200000

/-- §1411(c)(1): interest, dividends and net gain, less the capital loss allowed for income tax. Two separate rules on a
loss: "The calculation of net gain may not be less than zero" (26 CFR 1.1411-4(d)(2)), and the part of it that §1211(b)
allows against other income is a deduction of (c)(1)(B): "Losses described in section 165 ... are allowed as properly
allocable deductions to the extent such losses exceed the amount of gain" (1.1411-4(f)(4)(i); (d)(3)(ii) Example 1: "A may
reduce net investment income by the $3,000 of the excess of capital losses over capital gains allowed for income tax
purposes under section 1211(b)"). Excluded: tax-exempt interest (not gross income), IRA and pension distributions
(§1411(c)(5)), social security, wages and self-employment income (§1411(c)(6)). Rents, royalties, passive income and the
other (c)(1)(B) deductions are not in `Household`. May be negative: what the caller adds is set off against it. -/
def netInvestmentIncomeSigned (h : Household) : Int :=
  h.taxableInterest + h.ordinaryDividends + max 0 (h.shortTermGains + h.longTermGains - max 0 h.niitExcludedPlanGain)
    - capitalLossDeduction h

/-- §1411(c)(1): "the excess (if any)". -/
def netInvestmentIncome (h : Household) : Int := max 0 (netInvestmentIncomeSigned h)

/-- §1411(a)(1): 3.8% of the lesser of net investment income and MAGI over the threshold. MAGI is AGI (the §1411(d)
§911 add-back is not modelled). Rounded to the nearest dollar. -/
def niit (h : Household) (agi : Int) : Int :=
  roundDollar (38 * min (netInvestmentIncome h) (max 0 (agi - niitThreshold h.filing))) 1000

end TaxCode26.Individual.A

-- B6 statute tests: begin (dollars, taxable year 2026; expected values from the anchored loss limit (UsGlobal/Anchors.lean) and IRC § 1211 (b); not the model's output)
/- IRC § 1211 (b): a net capital loss is allowed up to $3,000 ($1,500 for a married person filing separately).
   single, short-term loss 10,000: 3,000; single, net loss 2,000 (gain 1,000, loss 3,000): 2,000;
   married filing separately, long-term loss 10,000: 1,500; net gain 5,000: no deduction. -/
-- provenance: statute (IRC § 1211 (b), via anchor anchor_TaxCode26_Individual_A_capitalGainLine)
#guard TaxCode26.Individual.A.capitalLossDeduction { filing := .single, head := ⟨40, false⟩, shortTermGains := -10000 } == 3000
#guard TaxCode26.Individual.A.capitalLossDeduction { filing := .single, head := ⟨40, false⟩, shortTermGains := -3000, longTermGains := 1000 } == 2000
#guard TaxCode26.Individual.A.capitalLossDeduction { filing := .mfs, head := ⟨40, false⟩, longTermGains := -10000 } == 1500
#guard TaxCode26.Individual.A.capitalLossDeduction { filing := .single, head := ⟨40, false⟩, longTermGains := 5000 } == 0
-- provenance: statute (26 CFR 1.1411-4(d)(3)(ii) Example 1: wages 300,000, interest 5,000, gain 10,000, loss 40,000: 3,000
-- of the loss is deducted; IRC § 1411 (a)(1): 3.8 % of 2,000)
#guard [(5000, -40000, 10000), (20000, -10000, 0), (20000, -2999, 0), (2000, -10000, 0), (20000, 0, 5000)].map (fun (i, s, l) =>
    TaxCode26.Individual.A.netInvestmentIncome { filing := .single, head := ⟨40, false⟩, wages := 300000, taxableInterest := i, shortTermGains := s, longTermGains := l })
  == [2000, 17000, 17001, 0, 25000]
#guard TaxCode26.Individual.A.niit { filing := .single, head := ⟨40, false⟩, wages := 300000, taxableInterest := 5000, shortTermGains := -40000, longTermGains := 10000 } 302000 == 76
#guard TaxCode26.Individual.A.netInvestmentIncome { filing := .mfs, head := ⟨40, false⟩, wages := 200000, taxableInterest := 20000, shortTermGains := -10000 } == 18500
-- B6 statute tests: end
