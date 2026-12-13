import IeGlobal.Y2026.Pit.Params
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `IeTax/Model.lean` by y2026/tools/pit_copy.py (namespace IeTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Ireland 2025: income tax, USC, PRSI and benefits, built from TaxKernel parts

Kernel parts used: `Schedule` (income tax bands, USC bands), `Rule` (rounding), `Credit`/`applyCredits` (tax credits,
the home carer credit's withdrawal as a `Taper`), `Contribution` (USC: an all-or-nothing exemption at €13,000 is a
`floor`), `Surcharge` (the 3 % USC surcharge on non-PAYE income above €100,000), `Unit` (joint vs separate).
Written here because the kernel has no part for them (kernel gaps): the **partially transferable band** of
s. 15(3) (the married band rises by the lower earner's income, capped); the **age exemption with marginal relief**
of s. 188 (an exemption limit whose glide caps the *whole liability* at 40 % of the excess, not a rate of a base);
**weekly PRSI with a tapering credit** (SWCA s. 13(2)(b): a weekly floor with a credit withdrawn at 1/6), with a
rate that changes on 1 October; **a benefit withdrawn against net income** (working family payment, s. 229).

All money in cents. A household's adults are `Person`s; investment income, gains and pension contributions are
household totals in the contract and are split between two adults with `half1`/`half2` (contract rule).
-/

namespace IeTax26
open TaxKernel

structure Person where
  age : Nat := 40
  wages : Int := 0          -- PAYE employment income (Schedule E), cents
  pension : Int := 0        -- occupational pension (PAYE emoluments; no PRSI), cents
  oneParentPayment : Int := 0 -- actual taxable One-Parent Family Payment received, cents
  se : Int := 0             -- trading / professional profits (Schedule D Case I/II), cents
  dividends : Int := 0      -- Schedule F (Irish dividends; DWT credited, final tax at marginal rates), cents
  rent : Int := 0           -- Case V rental income, cents
  interest : Int := 0       -- deposit interest under DIRT (s. 261(c): final liability), cents
  gains : Int := 0          -- chargeable gains (CGT, a separate tax), cents
  /-- Y2026 (MQ3): the date the gains were made (the line's `"date"`; `""`: undated), for the s. 28(3) rate -/
  cgtDate : String := ""
  contrib : Int := 0        -- pension contributions claimed (s. 774 / s. 787), cents
  /-- a proprietary director (s. 472(1): more than 15 % of the shares): wages are not "emoluments" for the employee
  credit but are earned income for the earned income credit (s. 472AB), and are reckonable emoluments for Class S
  PRSI (SWCA s. 21(1)(c)) instead of Class A (the 50 %+ shareholder case, the Department's scope rule) -/
  director : Bool := false
  /-- Declared whole-year employment under SI312/1996 art.88; not inferred from wages. -/
  prsiClassJ : Bool := false
  /-- Actual rule year; zero uses the supplied parameter year for direct library calls. -/
  prsiRuleYear : Nat := 0
  /-- Actual Case I/II capital allowances already deducted from se, cents.
  SWCA Sch.1 Part3 para3 adds them back only for the qualification threshold. -/
  prsiBusinessCapitalAllowances : Option Int := none
  /-- Actual birth year; not inferred from the contract's integer age. -/
  prsiBirthYear : Option Nat := none
  /-- Actual State pension (contributory) award before/during the represented year.
  Explicit false asserts no award before or through year end; absent is unknown. -/
  statePensionContributoryAwarded : Option Bool := none
  /-- Declared full eligibility for medical services at some point in the rule year. -/
  uscFullMedicalCardEligible : Option Bool := none
  /-- Actual valid claim and qualifying payments apportioned to this year, cents. -/
  rentQualifyingPayments : Option Int := none
  /-- gfr1b (2026-11-30): a non-resident with no claim under TCA 1997 s. 1032(2)/(3): no personal tax credits
  (`IeTax26.ieNoCredits`). -/
  noCredits : Bool := false
  deriving Repr, Inhabited

/-- PAYE emoluments (s. 472 "emoluments": income under the PAYE system): wages and occupational pension. -/
def Person.emol (p : Person) : Int := p.wages + p.pension

/-- Relief for pension contributions: the age-related percentage of earnings capped at €115,000 (s. 774(7)(c),
s. 787(8), s. 790A). Relevant earnings here are wages and trading income. -/
def Person.pensionRelief (p : Person) : Int :=
  min (pos p.contrib) (pensionPct p.age * min (pos (p.wages + p.se)) pensionEarningsCap / BP)

/-- Total income for income tax (s. 3, before DIRT interest, which is taxed at source as a final liability). -/
-- TCA1997 s.384(2)-(3): an excess Case V deficiency "shall be carried forward"
-- against subsequent Case V profits; it is not deductible from wages/other income.
-- Keep the signed rent input, but include only positive net Case V income here.
def Person.totalIncome (p : Person) : Int := pos (p.emol + p.oneParentPayment + p.se + p.dividends + pos p.rent - p.pensionRelief)

/-- s. 472(4): the lesser of €2,000 and the standard rate on the emoluments. -/
def Person.employeeCr (p : Person) (y : YP := yp2025) : Int :=
  min y.employeeCredit (standardRate * pos ((if p.director then p.pension else p.emol) + p.oneParentPayment) / BP)

/-- s. 472AB(2),(3): the lesser of €2,000 and 20 % of earned income other than PAYE emoluments, with the employee
credit no more than €2,000 for the individual's income. -/
def Person.earnedCr (p : Person) (y : YP := yp2025) : Int :=
  min (y.earnedIncomeCredit - p.employeeCr y)
    (min y.earnedIncomeCredit (standardRate * pos (p.se + (if p.director then p.wages else 0)) / BP))

def Person.ownCredits (p : Person) (y : YP := yp2025) : Int := p.employeeCr y + pos (p.earnedCr y)

/-- TCA473B actual qualifying payments; only researched2025/2026.
The optional amount denotes a valid claim, not merely an expense estimate. -/
def Person.rentPayment (p : Person) (y : YP := yp2025) : Int :=
  let year := if p.prsiRuleYear == 0 then y.year else p.prsiRuleYear
  if year == 2025 || year == 2026 then pos (p.rentQualifyingPayments.getD 0) else 0

/-- The income tax bands: 20 % up to the band, 40 % above (s. 15 Table). -/
def bands (band : Int) : Schedule := Schedule.ofList [(0, standardRate), (band, higherRate)]

/-- Gross income tax (cents, rounded down to the cent) on taxable income `ti` with standard rate band `band`. -/
def grossTax (band ti : Int) : Int := (bands band).tax Rule.unitDown ti

/-- s. 188: exempt up to the limit; between the limit and twice the limit, tax limited to 40 % of the excess. -/
def ageExemption (limit total tax : Int) : Int :=
  if total ≤ limit then 0
  else if total ≤ 2 * limit then min tax (ageMarginalRate * (total - limit) / BP)
  else tax

/-- s. 188(2A): the increase of the limit for qualifying children. -/
def ageChildIncrease (n : Nat) : Int :=
  ageExemptChild12 * (min n 2 : Nat) + ageExemptChild3 * (n - 2 : Nat)

/-! ## DIRT -/
/-- TCA 1997 s. 256(1) "appropriate tax" (33 %), s. 261(c)-(d): DIRT deducted at source on deposit interest. -/
def dirt (p : Person) : Int := Rule.unitDown.ofTicks (dirtRate * pos p.interest)

/-- TCA 1997 ss. 188, 261(c), 267(1)(a),(3) (Revenue Notes for Guidance, FA 2025 ed., Parts 7 & 8):
For an individual/couple eligible for s. 188 age exemption (aged 65+) with deposit interest `interest`
and DIRT deducted at source `d`, two statutory routes exist and the taxpayer takes the lower total tax:
1. No s. 267(3) repayment claim (s. 261(c)(i)(I), (c)(ii)(I)-(II)): the s. 188 exemption limit is
   increased by `interest` (so `(ti + interest) - (limit + interest) = ti - limit` and the 2x marginal
   relief ceiling is `2 * limit + interest`, i.e. `ti ≤ 2 * limit`), applied to non-DIRT tax `t0`; DIRT `d` stands.
2. With s. 267(3) repayment claim (s. 261(c)(i)(II), (c)(ii), s. 267(3)): normal s. 188 limit `limit`
   applies to total income `ti + interest`, with relevant interest taxed at the DIRT rate (gross tax `g + d`),
   personal credits `cr` and s. 188 applied, allowing full or partial repayment of DIRT.
Returns `(nonDirtTax, netDirt, rentCreditApplied)`. -/
def applyAgeExemptionAndDirt (old : Bool) (limit ti interest g cr t0 d rcCap : Int) : Int × Int × Int :=
  if !old then
    let rc := min (pos t0) rcCap
    (t0 - rc, d, rc)
  else
    -- Route 1: s. 261(c)(i)(I), no s. 267(3) claim (exemption limit increased by relevant interest)
    let t1 := ageExemption limit ti t0
    let rc1 := min (pos t1) rcCap
    let nonDirt1 := t1 - rc1
    let tot1 := nonDirt1 + d
    if d ≤ 0 then (nonDirt1, 0, rc1)
    else
      -- Route 2: s. 267(3) repayment claim (s. 261(c)(i)(II) & (c)(ii): normal s. 188 limit on total income incl. interest)
      let t2Raw := applyCredits (g + d) [cr] []
      let t2 := ageExemption limit (ti + pos interest) t2Raw
      let rc2 := min (pos t2) rcCap
      let tot2 := t2 - rc2
      if tot2 < tot1 then (pos (tot2 - d), min d tot2, rc2)
      else (nonDirt1, d, rc1)

/-! ## Single assessment (one person) -/

structure ITResult where
  tax : Int            -- income tax after credits and s. 188 (cents), without DIRT
  grossTax : Int
  credits : Int
  band : Int
  taxable : Int
  homeCarer : Int := 0
  rentCredit : Int := 0
  dirtNet : Int := 0   -- net DIRT after any s. 267(3) repayment (cents)
  option : String
  deriving Repr, Inhabited

/-- An individual assessed as a single person. `spcc`: entitled to the single person child carer credit (s. 462B)
and the Part 2 band; `kids`: qualifying children for s. 188(2A). -/
def singleIT (p : Person) (spcc : Bool) (kids : Nat) (y : YP := yp2025) : ITResult :=
  let band := if spcc then y.bandSPCC else y.bandSingle
  let ti := p.totalIncome
  let g := grossTax band ti
  -- gfr1b: TCA 1997 s. 1032(1): a non-resident is not entitled to the personal allowances, credits and reliefs of
  -- the table to s. 458 (basic, employee, earned income, age, SPCC and rent credits) unless s. 1032(2)/(3) applies.
  let cr := if p.noCredits then 0 else y.basicCreditSingle + (if spcc then y.spccCredit else 0) + p.ownCredits y
    + (if p.age ≥ ageCreditAge then ageCreditSingle else 0)
  let t0 := applyCredits g [cr] []
  -- TCA473B(2)/(13), FA2024s5: individual specified amount "€5,000",
  -- cap "€1,000"; appropriate percentage is the standard rate.
  -- Revenue15-01-11A examples15/16: after all other credits/reliefs/allowances.
  let rcCap := if p.noCredits then 0 else standardRate * min (eur 5000) (p.rentPayment y) / BP
  let (netTax, netDirt, rc) := applyAgeExemptionAndDirt (p.age ≥ ageCreditAge)
    (ageExemptSingle + ageChildIncrease kids) ti p.interest g cr t0 (dirt p) rcCap
  { tax := netTax, grossTax := g, credits := cr + rc, band, taxable := ti, rentCredit := rc, dirtNet := netDirt,
    option := if spcc then "single person child carer (Part 2)" else "single (Part 1)" }

/-! ## Joint assessment (married couple / civil partners, s. 1017) -/

/-- s. 15(3): the Part 3 band increased by the lesser of €35,000 and the lower spouse's specified income. -/
def bandIncrease (inc1 inc2 : Int) : Int := min bandIncreaseCap (pos (min inc1 inc2))

/-- s. 466A(6): the home carer credit reduced by half the carer spouse's income above €7,200. -/
def homeCarerCr : Credit := { full := homeCarerCredit, start := homeCarerIncomeLimit, num := 1, den := 2 }

-- provenance: property (well-formedness of the parameter record)
theorem homeCarerCr_valid : TaxKernel.Credit.wf homeCarerCr = true := by decide

def jointIT (p1 p2 : Person) (kids : Nat) (y : YP := yp2025)
    (homeCarerStatus : String := "") (homeCarerSpouse : Option Nat := none)
    (homeCarerPreviousCredit : Int := 0) (homeCarerRuleYear : Nat := 0) : ITResult :=
  let i1 := p1.totalIncome
  let i2 := p2.totalIncome
  let ti := i1 + i2
  let old := p1.age ≥ ageCreditAge || p2.age ≥ ageCreditAge
  let base := y.basicCreditMarried + p1.ownCredits y + p2.ownCredits y + (if old then ageCreditMarried else 0)
  -- option A: the increased band (s. 15(3))
  let bandA := y.bandMarried + min y.bandIncreaseCap (pos (min i1 i2))
  let gA := grossTax bandA ti
  let tA := applyCredits gA [base] []
  -- TCA466A(1)-(6): declared current qualification and the named carer's income.
  -- Unknown facts retain the legacy calculation as a conditional estimate.
  let currentCredit (income : Int) :=
    ({ homeCarerCr with full := y.homeCarerCredit } : Credit).value 0 income
  -- TCA466A(7): "shall not exceed" the immediately preceding credit, with no
  -- consecutive retention. The reader accepts only declared ordinary history.
  -- FA(No.2)2023s9(e): "€1,800" for2024; FA2024s3(f): "€1,950" from2025.
  -- The plain household interface can use a fallback YP; the care year is explicit.
  let careYear := if homeCarerRuleYear == 0 then y.year else homeCarerRuleYear
  let previousCap := if careYear == 2025 then eur 1800 else if careYear == 2026 then eur 1950 else 0
  let retained := min previousCap (pos homeCarerPreviousCredit)
  let hc := if homeCarerStatus == "notQualified" then 0
    else if homeCarerStatus == "qualified" then
      match homeCarerSpouse with
      | some 0 => max (currentCredit (i1 + p1.interest)) retained
      | some 1 => max (currentCredit (i2 + p2.interest)) retained
      | _ => 0
    -- FA2000 s.12 / TCA466A(1)-(2): actual qualifying care is not proved by
    -- two earnings amounts. An undeclared household with two earners uses the
    -- ordinary band; a declared qualifying carer can have earnings. Retain the
    -- existing sole-earner conditional estimate when a partner has no wages/trade.
    else if kids > 0 && ((p1.wages == 0 && p1.se == 0) || (p2.wages == 0 && p2.se == 0)) then
      currentCredit (min (i1 + p1.interest) (i2 + p2.interest)) else 0
  let gB := grossTax y.bandMarried ti
  let tB := applyCredits gB [base + hc] []
  let useB := hc > 0 && tB < tA
  let (t0, g, band, cr, opt) :=
    if useB then (tB, gB, y.bandMarried, base + hc, "joint, home carer credit (s. 466A)")
    else (tA, gA, bandA, base, "joint, increased band (s. 15(3))")
  -- TCA473B(4): spouse/partner qualifying payments deemed paid by claimant.
  -- FA2024s5: joint specified amount "€10,000", aggregate cap "€2,000".
  let rcCap := standardRate * min (eur 10000) (p1.rentPayment y + p2.rentPayment y) / BP
  let (netTax, netDirt, rc) := applyAgeExemptionAndDirt old
    (ageExemptMarried + ageChildIncrease kids) ti (pos p1.interest + pos p2.interest) g cr t0 (dirt p1 + dirt p2) rcCap
  { tax := netTax, grossTax := g, credits := cr + rc, band, taxable := ti, homeCarer := if useB then hc else 0,
    rentCredit := rc, dirtNet := netDirt, option := opt }

/-! ## CGT -/
-- Y2026 (MQ3): the s. 28(3) rate of the gains' date (`cgtRateOn`: 31 % from 7 October 2026)
def cgt (p : Person) : Int := Rule.unitDown.ofTicks (cgtRateOn p.cgtDate * pos (p.gains - cgtExemption))

/-! ## Universal social charge -/

/-- Aggregate income for USC (TCA 1997 s. 531AM(1) Table (a)-(b), s. 531AU; FA 2011 s. 3):
PAYE emoluments and other income, before pension contributions; DIRT interest excluded (s. 531AM(1)(b)(iii));
s. 381 sideways trading losses cannot reduce relevant emoluments or non-trading income for USC
("without regard to any amount deductible from or deductible in computing total income", s. 531AM(1) Table (b)). -/
def Person.uscIncome (p : Person) : Int := pos p.emol + pos p.se + pos p.dividends + pos p.rent
/-- Relevant (non-PAYE) income for the s. 531AN(2) surcharge (TCA 1997 s. 531AM(1) Table (b)). -/
def Person.relevantIncome (p : Person) : Int := pos p.se + pos p.dividends + pos p.rent

/-- USC as a kernel `Contribution`: nothing up to €13,000, the whole income above (`floor`). -/
def uscStd : Contribution := { name := "USC", sched := uscSchedule, floor := uscExempt + 1 }

-- provenance: property (well-formedness of the parameter record)
theorem uscStd_valid : TaxKernel.Contribution.wf uscStd = true := by decide
def uscRed : Contribution := { name := "USC (70+)", sched := uscReducedSchedule, floor := uscExempt + 1 }

-- provenance: property (well-formedness of the parameter record)
theorem uscRed_valid : TaxKernel.Contribution.wf uscRed = true := by decide
def uscSurcharge : Surcharge := Surcharge.above uscSurchargeRate uscSurchargeFrom

-- provenance: property (well-formedness of the parameter record)
theorem uscSurcharge_valid : TaxKernel.Surcharge.wf uscSurcharge = true := by decide

/-- USC with a given pair of schedules (standard, reduced): the 2025 law by default; the checks also use 2026. -/
def uscWith (std red : Schedule) (p : Person) (ruleYear : Nat := 2025) : Int :=
  let a := p.uscIncome
  -- TCA531AN(3), FA2020s2(3): "does not exceed €60,000", "aged under70"
  -- and "full eligibility"; FA2025s2 extends expiry to2028 from2026.
  let medical := (ruleYear == 2025 || ruleYear == 2026) && p.age < uscReducedAge &&
    p.uscFullMedicalCardEligible == some true
  let c : Contribution := if (p.age ≥ uscReducedAge || medical) && a ≤ uscReducedLimit
    then { uscRed with sched := red } else { uscStd with sched := std }
  if a ≤ uscExempt then 0
  else Rule.unitDown.ofTicks (c.ticks a + uscSurcharge.ticks p.relevantIncome)

def usc (p : Person) (y : YP := yp2025) : Int :=
  let year := if p.prsiRuleYear == 0 then y.year else p.prsiRuleYear
  uscWith y.uscSchedule uscReducedSchedule p year

/-! ## PRSI -/

/-- One week's Class A1 employee contribution, in units of 1/60000 cent (exact: rate in bp, credit in sixths):
nothing up to €352; from €352.01 to €424 the rate less the credit €12 − (w − €352.01)/6; above €424 the rate. -/
def prsiWeekX (rate w : Int) : Int :=
  if w ≤ prsiWeeklyFloor then 0
  else if w ≤ prsiCreditTop then pos (6 * rate * w - (60000 * prsiCreditMax - 10000 * (w - prsiCreditBase)))
  else 6 * rate * w

/-- Readings that reproduce other calculators (for attributing differences; the default is the statute). -/
structure Reading where
  /-- PRSI Class A1 at 4.1 % for every week of 2025 (the OECD's convention for 2025, F2) -/
  prsiFlat41 : Bool := false
  /-- PRSI Class A1 at the year's first rate for every week (`--prsi-first-rate`): OECD TaxBEN's reading for 2024
  (4 % all year; the statute: 4.1 % from 1 October 2024). -/
  prsiFirstRate : Bool := false
  /-- Published JRC J2.0+ employee Class A component, 2022-2025,
  full-year ordinary employment; selected only with `--euromod-prsi`. -/
  euromodPrsi : Bool := false
  /-- working family payment without the s. 229(2) rounding of the weekly rate up to the euro (the OECD's, F4) -/
  wfpExact : Bool := false
  /-- no €20 minimum WFP payment (s. 229(2) prescribed amount), to show its effect -/
  wfpNoMinimum : Bool := false
  deriving Repr, Inhabited

/-- SWCA12(1)(a)(ii)/20(1)(a)(ii), replaced by SWMPA2023 ss.30/32,
effective1January2024: born on/after1January1958, under70, no State pension
(contributory) awarded. Facts describe the full represented contribution year;
birth year must agree with the given integer age at some point in that year. -/
def Person.prsiContinuing (p : Person) (y : YP := yp2025) : Bool :=
  let year := if p.prsiRuleYear == 0 then y.year else p.prsiRuleYear
  if (year != 2025 && year != 2026) || p.age < prsiAgeLimit || p.age ≥ 70 then false else
  match p.prsiBirthYear, p.statePensionContributoryAwarded with
  | some birth, some false => birth ≥ 1958 &&
      (birth + p.age == year || birth + p.age + 1 == year)
  | _, _ => false

/-- Published JRC J2.0+ `tscee_ie` comparison, not the annual statutory rule.
IE.xml: `dag >= 16 & dag <= 66`, `352#w`, `12#w`, `352.02#w`,
withdrawal `1/6`; rate `4%` in IE_2022/2023, `4.1%` in IE_2024/2025.
DefPeriod.GetPeriods: `#w = 365.0/12.0/7.0` monthly (also in leap years).
For twelve ordinary employment months, annual credit is the nonnegative
weekly credit times365/7. Preserve exact fractions until final cent rounding.
Sources/immutable version/hash and unrepresented conditions: owner LAW_NOTES.
Declared Class J/director employment retains its separate calculation. -/
def prsiAEuromod (p : Person) (year : Nat) : Int :=
  if p.age < 16 || p.age > 66 || p.director || p.prsiClassJ then 0 else
  let wages := pos p.wages
  if 7 * wages ≤ 365 * 35200 then 0 else
  let rate : Int := if year ≤ 2023 then 400 else 410
  let creditNumerator := pos (6 * 1200 * 365 - pos (7 * wages - 35202 * 365))
  divR .halfUp (pos (42 * rate * wages - 10000 * creditNumerator)) 420000

/-- Class A1 under the represented equal-weekly-pay profile. SWCA 2005 s.13(2)(b):
"reckonable earnings in that week" and "the difference between €12 and one-sixth
of the difference ... and €352.01". Keep the annual wages/number-of-pay-weeks
fraction through that calculation; round the annual contribution to cents once.
The dated rates and weekly-pay assumptions remain those of the selected year. -/
def prsiA (p : Person) (rd : Reading := {}) (y : YP := yp2025) : Int :=
  let year := if p.prsiRuleYear == 0 then y.year else p.prsiRuleYear
  if rd.euromodPrsi && year ≥ 2022 && year ≤ 2025 then prsiAEuromod p year else
  -- SWCA 2005 ss. 3(1)(a),(c), 12(1)(a)(i) (over age 16 = attained 16th birthday); SI 312/1996 art. 88(2)(a)(i).
  if p.age < 16 || (p.age ≥ prsiAgeLimit && !(p.prsiContinuing y)) || p.director || p.prsiClassJ then 0 else
  let wages := pos p.wages
  -- SWCA 2005 s.13(2)(a),(b),(db): compare the exact weekly fraction with the
  -- statutory limits, retaining y.payWeeks as its denominator in every term.
  let weekNumerator := fun (rate : Int) =>
    if wages ≤ prsiWeeklyFloor * y.payWeeks then 0
    else if wages ≤ prsiCreditTop * y.payWeeks then
      pos (6 * rate * wages - (60000 * prsiCreditMax * y.payWeeks -
        10000 * (wages - prsiCreditBase * y.payWeeks)))
    else 6 * rate * wages
  -- the convention is the OECD's for 2025 only (4.1 % all year); for 2024 the OECD uses the statute's blend
  let x := if (rd.prsiFlat41 && y.year == 2025) || rd.prsiFirstRate then y.payWeeks * weekNumerator y.prsiRate1 else
    y.payWeeksAtRate1 * weekNumerator y.prsiRate1 + (y.payWeeks - y.payWeeksAtRate1) * weekNumerator y.prsiRate2
  divR .halfUp x (60000 * y.payWeeks)

/-- Ordinary Class S on represented reckonable income: SWCA 2005 s.21(1)(a),
subject to s.38BA (SWMPA 2024 ss.5 and 9, effective 1 October 2024).
Section 38BA(3): "((A x C) + (B x D))/12", months at each enacted rate.
2025: 4.1% for nine months, 4.2% for three; 2026: 4.2%, then 4.35%
(SWMPA 2024 s.3(2)/(3), table row 9). Annual minimum EUR650: s.5(b).
Section 38BA(2) excludes PAYE emoluments. Declared directors with wages
retain the existing calculation pending PAYE-period and mixed-base inputs. -/
def prsiS (p : Person) (y : YP := yp2025) : Int :=
  let r := pos (p.se + p.dividends + p.rent + p.interest + (if p.director then p.wages else 0))
  let year := if p.prsiRuleYear == 0 then y.year else p.prsiRuleYear
  let researched := year == 2025 || year == 2026
  -- SWCA 2005 ss. 2(1), 20, 21(1)(a),(c),(f), Sch. 1 Part 3 paras. 3–4; SI 312/1996 arts. 50A(e), 92:
  -- earnings, occupational pensions (when Case I/II income removes the para. 4 exception), and
  -- capital allowances count for the EUR 5,000 qualification threshold, not the Class S percentage base.
  -- Positive Case I/II income distinguishes this business case from employed/pensioner persons with only unearned income.
  -- SWCA 2005 ss. 3(1)(a),(c), 20(1)(a)(i), 30E(1)(a),(1A)(i): over/attained age 16 means p.age ≥ 16.
  let aggregate := if researched && p.age ≥ 16 && p.se > 0 && r > 0 then
    r + (if p.director then 0 else pos p.wages) + pos p.pension + (p.prsiBusinessCapitalAllowances.getD 0)
    else r
  if p.age < 16 || (p.age ≥ prsiAgeLimit && !(p.prsiContinuing y && p.se > 0 &&
      !(p.director && p.wages > 0))) || aggregate < prsiClassSThreshold then 0
  else
    let amount := if (y.year == 2025 || y.year == 2026) && !(p.director && p.wages > 0) then
      divR .halfUp ((9 * y.prsiRate1 + 3 * y.prsiRate2) * r) (12 * BP)
    else divR .halfUp (y.prsiClassSNum * r) prsiClassSDen
    -- SWCA 2005 Part 2 Ch. 5B ss. 30E(1A),(3), 30F(1),(1A) (inserted by SWP(MP)A 2013 s. 6 & SWPA 2013 s. 3),
    -- s. 38BA(1)(d) (SW(MP)A 2024 s. 9): an employed contributor or occupational pensioner with no Case I/II
    -- income and no reckonable emoluments pays the percentage rate on unearned income (>= EUR 5,000) without
    -- the EUR 650 self-employed minimum of s. 21(1)(a).
    let chapter5B := p.se ≤ 0 && !p.director && ((p.wages > 0 && !p.prsiClassJ) || p.pension > 0)
    if chapter5B then amount else max prsiClassSMin amount

/-- Ordinary child benefit for a continuously eligible standard-rate child.
SWCA2005 s.221(1): monthly EUR140 from 1 January 2016 (SWPA2015 s.7).
2022: once-off double payment on 1 November 2022 (+EUR140 per child, 13 payments total),
funded under Appropriation Act 2022 (No. 45 of 2022) s.1(1) & Sch.1 Vote 37 (Subhead A.32),
audited in C&AG Appropriation Account 2022 Vote 37 Subhead A.32 ("The cost of the double
payment in November 2022 was €175 million") and Citizens Information Board Budget 2023.
SI325/2023 art.2: June 2023 payment "shall be increased by €100.00 per child";
SI572/2023 art.2: December 2023 payment "shall be increased by 100%".
SI602/2024 art.2(2)/(3): payments for 5 November and 3 December 2024
"shall be increased by 100%"; art.2(4) excludes the separate s.221B entitlement.
These temporary increases do not extend to 2025/2026. The existing full-year
monthly-entitlement convention is used; partial-year eligibility, multiple-birth
rates and the separate s.221B payment require further inputs. -/
def childBenefitPerYear (year : Nat) : Int :=
  if year == 2024 then 14 * childBenefitMonthly
  else if year == 2023 then 13 * childBenefitMonthly + eur 100
  else if year == 2022 then 13 * childBenefitMonthly
  else 12 * childBenefitMonthly

/-! ## The household -/

structure HH where
  persons : List Person
  married : Bool
  kids : Nat            -- qualified children (under 18)
  homeCarerStatus : String := ""
  homeCarerSpouse : Option Nat := none
  homeCarerPreviousCredit : Int := 0
  homeCarerRuleYear : Nat := 0
  deriving Repr, Inhabited

inductive Election where
  | best        -- the lower of joint and single assessment (both are open to a married couple, s. 1018)
  | jointOnly
  | singleOnly
  deriving Repr, DecidableEq, Inhabited

structure HHResult where
  it : Int
  itParts : List ITResult
  assessment : String
  jointTax : Int
  singleTax : Int
  dirt : Int
  usc : Int
  uscEach : List Int
  cgt : Int
  prsiA : Int
  prsiS : Int
  cb : Int
  oneParentPayment : Int := 0
  wfpWeekly : Int
  wfp : Int
  familyIncomeWeekly : Int
  deriving Repr, Inhabited

def sumL (l : List Int) : Int := l.foldl (· + ·) 0

def hhCalc (h : HH) (el : Election := .best) (rd : Reading := {}) (y : YP := yp2025) : HHResult :=
  let ps := h.persons
  let (it, dirtT, parts, how, jt, st) :=
    match ps with
    | [p] =>
      let r := singleIT p (h.kids > 0) h.kids y
      (r.tax, r.dirtNet, [r], r.option, r.tax, r.tax)
    | [p1, p2] =>
      if h.married then
        let j := jointIT p1 p2 h.kids y h.homeCarerStatus h.homeCarerSpouse h.homeCarerPreviousCredit h.homeCarerRuleYear
        let s1 := singleIT p1 false 0 y
        let s2 := singleIT p2 false 0 y
        let st := s1.tax + s2.tax
        let sDirt := s1.dirtNet + s2.dirtNet
        let useSingle := match el with
          | .singleOnly => true
          | .jointOnly => false
          | .best => st + sDirt < j.tax + j.dirtNet
        if useSingle then (st, sDirt, [s1, s2], "single assessment of each spouse (s. 1018 election)", j.tax, st)
        else (j.tax, j.dirtNet, [j], j.option, j.tax, st)
      else
        -- cohabitants: each single; no single person child carer credit (s. 462B excludes cohabitants)
        let s1 := singleIT p1 false h.kids y
        let s2 := singleIT p2 false 0 y
        (s1.tax + s2.tax, s1.dirtNet + s2.dirtNet, [s1, s2], "unmarried: each assessed alone", s1.tax + s2.tax, s1.tax + s2.tax)
    | _ => (0, 0, [], "unsupported", 0, 0)
  let uscs := ps.map fun p => usc p y
  let uscT := sumL uscs
  let cgtT := sumL (ps.map cgt)
  let pa := sumL (ps.map fun p => prsiA p rd y)
  let pss := sumL (ps.map fun p => prsiS p y)
  let cb := childBenefitPerYear y.year * h.kids
  -- SWCA227, SI142/2007 arts.173-174: OPF is income, not a listed disregard.
  let opf := sumL (ps.map (·.oneParentPayment))
  let gross := sumL (ps.map fun p => p.wages + p.pension + p.se + p.dividends + p.rent + p.interest) + opf
  let earns := sumL (ps.map fun p => p.wages + p.se) > 0
  -- SWCA227 weekly family income deducts contributions under13(2)(b)/14,
  -- not self-employment contributions under21. Preserve earlier rule years.
  let ruleYear := match ps with
    | p :: _ => if p.prsiRuleYear == 0 then y.year else p.prsiRuleYear
    | [] => y.year
  let wfpClassS := if ruleYear == 2025 || ruleYear == 2026 then 0 else pss
  let fiWeekly := (gross - it - dirtT - uscT - pa - wfpClassS) / y.payWeeks
  let thr := y.wfpThreshold h.kids
  let wfpW := if h.kids > 0 && earns && fiWeekly < thr then
      -- s. 229(1)-(2): 60 % of the shortfall, a fraction of €1 counted as €1
      let r := if rd.wfpExact then wfpRate * (thr - fiWeekly) / BP
               else 100 * ceilDiv (wfpRate * (thr - fiWeekly)) (BP * 100)
      if rd.wfpNoMinimum then r else max wfpMinimum r
      else 0
  { it := it + dirtT, itParts := parts, assessment := how, jointTax := jt, singleTax := st, dirt := dirtT,
    usc := uscT, uscEach := uscs, cgt := cgtT, prsiA := pa, prsiS := pss, cb, oneParentPayment := opf, wfpWeekly := wfpW,
    wfp := y.payWeeks * wfpW, familyIncomeWeekly := fiWeekly }

end IeTax26

-- B2 statute tests: begin (2025, cents; expected values hand-computed from the provisions quoted in Params.lean; not the model's output)
-- provenance: statute (TCA 1997 s. 15 Table Part 1 "The first €44,000 - 20 per cent ... The remainder - 40 per cent"; s. 461(c) €2,000; s. 472(4) employee credit "the lesser of €2,000 and the standard rate" on the emoluments, quoted): wages €43,999 / €44,000 / €44,001 / €100,000 / €5,000
#guard (IeTax26.singleIT { wages := 4399900 } false 0).tax == 479980
#guard (IeTax26.singleIT { wages := 4400000 } false 0).tax == 480000
#guard (IeTax26.singleIT { wages := 4400100 } false 0).tax == 480040
#guard (IeTax26.singleIT { wages := 10000000 } false 0).tax == 2720000
#guard (IeTax26.singleIT { wages := 500000 } false 0).credits == 300000
-- provenance: statute (s. 15 Table Part 2 "The first €48,000"; s. 462B(3) €1,900, quoted): single person child carer, wages €48,000 / €48,001
#guard (IeTax26.singleIT { wages := 4800000 } true 0).tax == 370000
#guard (IeTax26.singleIT { wages := 4800100 } true 0).tax == 370040
-- provenance: statute (s. 464 age credit €245 at 65 or over; s. 188(2) limit €18,000 single, (5) marginal relief "40 per cent of the excess" up to twice the limit, (2A) +€575 for each of the first 2 children and €830 for each later one, quoted): wages €44,000 at 64 / 65; dividends at 66 of €18,000 / €18,001 / €20,000 / €36,000; limit with 1 and 3 children
#guard (IeTax26.singleIT { age := 64, wages := 4400000 } false 0).tax == 480000
#guard (IeTax26.singleIT { age := 65, wages := 4400000 } false 0).tax == 455500
#guard (IeTax26.singleIT { age := 66, dividends := 1800000 } false 0).tax == 0
#guard (IeTax26.singleIT { age := 66, dividends := 1800100 } false 0).tax == 40
#guard (IeTax26.singleIT { age := 66, dividends := 2000000 } false 0).tax == 80000
#guard (IeTax26.singleIT { age := 66, dividends := 3600000 } false 0).tax == 495500
#guard (IeTax26.singleIT { age := 66, dividends := 1857500 } false 1).tax == 0
#guard (IeTax26.singleIT { age := 66, dividends := 1998000 } false 3).tax == 0
#guard (IeTax26.singleIT { age := 66, dividends := 1998100 } false 3).tax == 40
-- provenance: statute (s. 28(3) CGT 33 %; s. 601(1) annual exemption €1,270; s. 256(1) DIRT 33 %, quoted): gains €1,270 / €1,271 / €11,270; interest €1,000
#guard IeTax26.cgt { gains := 127000 } == 0
#guard IeTax26.cgt { gains := 127100 } == 33
#guard IeTax26.cgt { gains := 1127000 } == 330000
-- Y2026 (MQ3) provenance: statute (TCA 1997 s. 28(3) as amended by Financial Resolution No. 3 of 6.10.2026, quoted at
-- cgtRateFrom7Oct2026; via anchors anchor_IeTax26_cgtRate_2026, anchor_IeTax26_cgtRateFrom7Oct2026): gains €11,270 less
-- €1,270 = €10,000: 33 % = €3,300 for a disposal on 6.10.2026, 31 % = €3,100 on 7.10.2026 and later
#guard IeTax26.cgt { gains := 1127000, cgtDate := "2026-10-06" } == 330000
#guard IeTax26.cgt { gains := 1127000, cgtDate := "2026-10-07" } == 310000
#guard IeTax26.cgt { gains := 1127000, cgtDate := "2026-12-31" } == 310000
#guard IeTax26.dirt { interest := 100000 } == 33000
-- provenance: statute (s. 531AM(2) no USC if income "does not exceed €13,000"; s. 531AN Table Part 1 (2025): first €12,012 at 0.5 %, next €15,370 at 2 %, next €42,662 at 3 %, remainder 8 %; s. 531AN(2) relevant income above €100,000 at 11 %; Table Part 2: 70 or over with income not over €60,000, 0.5 % then 2 %, quoted): income €13,000 / €13,001 / €27,382 / €70,044 / €100,000; self-employed €110,000; aged 70 at €60,000 / €60,001
#guard IeTax26.usc { wages := 1300000 } == 0
#guard IeTax26.usc { wages := 1300100 } == 7984
#guard IeTax26.usc { wages := 2738200 } == 36746
#guard IeTax26.usc { wages := 7004400 } == 164732
#guard IeTax26.usc { wages := 10000000 } == 404380
#guard IeTax26.usc { se := 11000000 } == 514380
#guard IeTax26.usc { age := 70, pension := 6000000 } == 101982
#guard IeTax26.usc { age := 70, pension := 6000100 } == 134603
-- provenance: statute (SWCA 2005 s. 13(2)(a) nothing where weekly earnings are "not more than €352"; (b) "more than €352 and not exceeding €424": reduced by "the difference between €12 and one-sixth of the difference between the reckonable earnings ... and €352.01"; 4.1 per cent, quoted): one week at €352 / €352.01 / €424 / €424.01, in 1/60000 cent
#guard IeTax26.prsiWeekX 410 35200 == 0
#guard IeTax26.prsiWeekX 410 35201 == 14594460
#guard IeTax26.prsiWeekX 410 42400 == 104294000
#guard IeTax26.prsiWeekX 410 42401 == 104306460
-- B2 statute tests: end

-- B5 statute tests: begin (cents; expected values by arithmetic from the anchored amounts (Anchors.lean) and the quoted provision; not the model's output)
-- provenance: statute (TCA 1997 s. 188 (2A): the exemption limit is increased by "€575 for each of the first 2" qualifying children "and €830 for each such child in excess of 2", via anchors anchor_IeTax26_ageExemptChild12_2026, anchor_IeTax26_ageExemptChild3_2026): increase for 0 / 1 / 2 / 3 / 5 children
#guard IeTax26.ageChildIncrease 0 == 0
#guard IeTax26.ageChildIncrease 1 == 57500
#guard IeTax26.ageChildIncrease 2 == 115000
#guard IeTax26.ageChildIncrease 3 == 198000
#guard IeTax26.ageChildIncrease 5 == 364000
-- B5 statute tests: end

-- B8 statute tests: begin
/- B8 (wrong-number detection): TCA 1997 s. 531AN Table Part 1 as substituted by Finance Act 2025 s. 2 (law/fa2025_act18_print.txt):
"The first €12,012 0.5 per cent / The next €16,688 2 per cent / The next €41,344 3 per cent / The remainder 8 per cent";
2026 USC on PAYE wages (cents): 28,700 -> 60.06 + 333.76 = 393.82; 70,044 -> + 1,240.32 = 1,634.14; 100,000 -> + 8 % x
29,956 = 2,396.48 -> 4,030.62. -/
-- provenance: statute (TCA 1997 s. 531AN (Finance Act 2025 s. 2), law/fa2025_act18_print.txt)
#guard [(2870000, 39382), (7004400, 163414), (10000000, 403062)].all fun (w, due) => IeTax26.usc { wages := w } IeTax26.yp2026 == due
-- B8 statute tests: end
