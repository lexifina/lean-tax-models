import UsGlobal.Y2026.Pit.TaxCode.Individual.Household

/-!
# Group B: deductions and taxable income, tax year 2025

Copied from 26 U.S.C. as amended through Pub. L. 119-138 (OLRC release point 119-138), read for taxable years
beginning in 2025. Where Pub. L. 119-21 (4 July 2025, "the 2025 Act") amended a provision only for taxable years
beginning after 31 December 2025 (its effective-date notes), the text in force for 2025 is the pre-amendment text;
each such case is noted on the definition.

Adjusted gross income is an input (group A computes it). Every amount is whole dollars (`Int`).

**Rounding.** The statute states no rounding for any percentage used here. The Form 1040 instructions (2025,
"Rounding Off to Whole Dollars") let filers round each amount half up to whole dollars; every percentage line below
is therefore computed with `roundDollar` (half up). Where a form line rounds differently (Schedule 1-A lines 11, 19,
28) the form's rule is the statute's own counting rule and is used exactly.

**Facts the shared `Household` lacks** are collected in `Facts` (every field defaults to the common case), and every
public function takes them as a trailing optional argument, so `standardDeduction h` etc. work as the brief asks.
-/

namespace TaxCode26.Individual.B
open TaxCode26.Individual

/-- Facts used by group B that `Household` does not carry. Defaults are the common case. -/
structure Facts where
  /-- §63(c)(6)(A): a married individual filing separately whose spouse itemizes. -/
  spouseItemizes : Bool := false
  /-- §63(f)(1)(B), (2)(B) via §151(b): on a separate return the spouse's age/blind amounts are allowed only if the
  spouse had no gross income and is not another taxpayer's dependent. -/
  spouseNoIncomeNotDependent : Bool := false
  /-- §151(d)(5)(C)(iv): the SSN (as defined in §24(h)(7)) of the taxpayer / spouse is on the return. -/
  headSsn : Bool := true
  spouseSsn : Bool := true
  /-- §224(e), §225(d): the SSN of the individual who received the tips / overtime is on the return. -/
  earnerSsn : Bool := true
  /-- §163(h)(4)(B)(iii): the vehicle identification number is on the return. -/
  vinReported : Bool := true
  /-- Amounts excluded under §§911, 931, 933 (added to AGI for every MAGI in this group). -/
  excludedIncome : Int := 0
  /-- §199A(b)(2)(B): W-2 wages of, and unadjusted basis of qualified property held by, the (single) business. -/
  qbiW2Wages : Int := 0
  qbiUbia : Int := 0
  /-- §199A(d)(2): the business is a specified service trade or business. -/
  qbiSstb : Bool := false
  /-- §63(e): `some true` elects to itemize, `some false` declines; `none` takes the larger. -/
  electItemize : Option Bool := none
  deriving Repr, Inhabited

/-! ## §63(c) standard deduction -/

/-- §63(c)(2)(C) as substituted by §63(c)(7)(A)(ii) (Pub. L. 119-21 §70102): "$15,750" "in any other case". Not
inflation-adjusted for 2025: §63(c)(7)(B)(i) switches §63(c)(4) off, and (B)(ii) indexes only years after 2025. -/
-- Y2026: Rev. Proc. 2025-32 4.14(1): $16,100 (32,200 joint, 24,150 head of household)
def basicOther : Int := 16100

/-- §63(c)(2): the basic standard deduction. (A) joint return or surviving spouse: "200 percent of the dollar amount
in effect under subparagraph (C)"; (B) head of household: $23,625 by (7)(A)(i); (C) any other case. -/
def basicStandard : Filing → Int
  | .mfj | .qss => 2 * basicOther
  -- Y2026: Rev. Proc. 2025-32 4.14(1)
  | .hoh => 24150
  | .single | .mfs => basicOther

/-- §63(c)(5) as inflation-adjusted for 2025 (Rev. Proc. 2024-40 §3.15(2); Form 1040 instructions 2025, Standard
Deduction Worksheet for Dependents): "the greater of" $1,350 or $450 plus earned income. -/
def dependentFloor : Int := 1350
def dependentAddOn : Int := 450

/-- Earned income for §63(c)(5) (§32(c)(2) meaning). `Household` has no separate field; we use wages plus net
earnings from self-employment, which is what Pub. 501 (2025) Example 4 does ($7,000 wages − $3,000 business loss).
The deduction for half of SE tax and taxable scholarships are not modelled. -/
def earnedIncome (h : Household) : Int := h.wages + h.seIncome

/-- §63(c)(5): the basic standard deduction of a dependent "shall not exceed the greater of" (A) $500 [$1,350] or
(B) $250 [$450] plus earned income. -/
def basicStandardFor (h : Household) : Int :=
  if h.canBeClaimedAsDependent then
    min (basicStandard h.filing) (max dependentFloor (dependentAddOn + earnedIncome h))
  else basicStandard h.filing

/-- §63(f)(3): "$750" for "an individual who is not married and is not a surviving spouse", otherwise $600; 2025
amounts $2,000 / $1,600 (Rev. Proc. 2024-40 §3.15(3); Form 1040 instructions 2025, chart for people born before
January 2, 1961, or blind). Marital status per §63(g)/§7703: a head of household is unmarried. -/
def additionalUnit : Filing → Int
  -- Y2026: Rev. Proc. 2025-32 4.14(3): $1,650, $2,050 if unmarried
  | .single | .hoh => 2050
  | .mfj | .mfs | .qss => 1650

/-- §63(f)(1)(A)/(2)(A): the taxpayer "has attained age 65 before the close of his taxable year" / "is blind". -/
def personBoxes (p : Person) : Int := (if p.age ≥ 65 then 1 else 0) + (if p.blind then 1 else 0)

/-- Number of §63(f) additional amounts. The spouse's amounts ((f)(1)(B), (2)(B)) need "an additional exemption
... allowable to the taxpayer for such spouse under section 151(b)"; §151(b) gives one only on a separate return for a
spouse with no gross income who is nobody's dependent. On a joint return both spouses are "the taxpayer" and each
counts under (A) (Treas. Reg. §1.151-1(b); Form 1040 chart). -/
def additionalCount (h : Household) (f : Facts := {}) : Int :=
  personBoxes h.head +
    match h.spouse with
    | none => 0
    | some s =>
      match h.filing with
      | .mfj => personBoxes s
      | .mfs => if f.spouseNoIncomeNotDependent then personBoxes s else 0
      | _ => 0

/-- §63(c)(3): the additional standard deduction. -/
def additionalStandard (h : Household) (f : Facts := {}) : Int := additionalCount h f * additionalUnit h.filing

/-- §63(c)(1): basic plus additional; §63(c)(6)(A): zero for "a married individual filing a separate return where
either spouse itemizes deductions" (here: the other spouse itemizes; this spouse electing to itemize is handled by
`deduction`). §63(c)(6)(B)–(D) (nonresident aliens, short years, estates) are not modelled. -/
def standardDeduction (h : Household) (f : Facts := {}) : Int :=
  if h.filing = .mfs ∧ f.spouseItemizes = true then 0
  else basicStandardFor h + additionalStandard h f

/-! ## Modified AGI (§151(d)(5)(C)(iii)(II), §163(h)(4)(C)(ii)(II), §164(b)(7)(B)(iv), §224(b)(2)(B), §225(b)(2)(B))

All five definitions are word for word the same: AGI "increased by any amount excluded from gross income under section
911, 931, or 933". -/
def magi (agi : Int) (f : Facts := {}) : Int := agi + f.excludedIncome

/-! ## §151(d)(5)(C) enhanced deduction for seniors (Pub. L. 119-21 §70103)

The brief calls this §151(f); the Act inserted it as §151(d)(5)(C) and there is no §151(f). -/

/-- §151(d)(5)(C)(iii)(I): "$75,000 ($150,000 in the case of a joint return)". -/
def seniorThreshold : Filing → Int
  | .mfj => 150000
  | _ => 75000

/-- §151(d)(5)(C)(i), (iii)(I): "the $6,000 amount ... shall be reduced (but not below zero) by 6 percent of so much
of the taxpayer's modified adjusted gross income as exceeds" the threshold. Schedule 1-A (2025) lines 31–35. -/
def seniorPerPerson (filing : Filing) (m : Int) : Int :=
  max 0 (6000 - roundDollar (6 * max 0 (m - seniorThreshold filing)) 100)

/-- §151(d)(5)(C)(ii): qualified individuals — (I) the taxpayer aged 65, (II) "in the case of a joint return" the
spouse aged 65; (iv) each needs an SSN on the return; (v) a married individual must file jointly. -/
def seniorCount (h : Household) (f : Facts := {}) : Int :=
  if h.filing = .mfs then 0 else
    (if h.head.age ≥ 65 ∧ f.headSsn = true then 1 else 0) +
    (match h.spouse with
     | some s => if h.filing = .mfj ∧ s.age ≥ 65 ∧ f.spouseSsn = true then 1 else 0
     | none => 0)

/-- §151(d)(5)(C): "a deduction in an amount equal to $6,000 for each qualified individual", each reduced. -/
def seniorDeduction (h : Household) (m : Int) (f : Facts := {}) : Int :=
  seniorCount h f * seniorPerPerson h.filing m

/-! ## §224 qualified tips (Pub. L. 119-21 §70201) -/

/-- §224(b)(2)(A): "$150,000 ($300,000 in the case of a joint return)"; the same for §225. -/
def tipsThreshold : Filing → Int
  | .mfj => 300000
  | _ => 150000

/-- §224(b)(2)(A), §225(b)(2)(A): "$100 for each $1,000 by which" MAGI exceeds the threshold. "For each $1,000"
counts whole thousands only; Schedule 1-A lines 11/19: "decrease the result to the next lower whole number". -/
def tipsReduction (filing : Filing) (m : Int) : Int := 100 * (max 0 (m - tipsThreshold filing) / 1000)

/-- §224(a), (b)(1) ("shall not exceed $25,000" — per return, not per spouse), (b)(2), (e) SSN, (f) joint return
if married. Qualified tips (§224(c), (d)) are taken as given in `Household.qualifiedTips`. -/
def tipsDeduction (h : Household) (m : Int) (f : Facts := {}) : Int :=
  if h.filing = .mfs ∨ f.earnerSsn = false then 0
  else max 0 (min (max 0 h.qualifiedTips) 25000 - tipsReduction h.filing m)

/-! ## §225 qualified overtime compensation (Pub. L. 119-21 §70202) -/

/-- §225(c)(1): the overtime pay "in excess of the regular rate". For time-and-a-half pay that is one third of the
overtime pay; Schedule 1-A instructions (2025) Examples 1, 4, 5 divide total overtime pay by 3. -/
def premiumOfTimeAndHalf (overtimePay : Int) : Int := overtimePay / 3

/-- Schedule 1-A instructions (2025) Examples 2–3: if the employer pays more than time-and-a-half, only the FLSA
"half" counts: half the regular-rate pay for the overtime hours. -/
def premiumOfRegularPay (regularPayForOvertimeHours : Int) : Int := regularPayForOvertimeHours / 2

/-- §225(b)(1): "$12,500 ($25,000 in the case of a joint return)". -/
def overtimeCap : Filing → Int
  | .mfj => 25000
  | _ => 12500

/-- §225(a), (b), (d) SSN, (e) joint return if married. -/
def overtimeDeduction (h : Household) (m : Int) (f : Facts := {}) : Int :=
  if h.filing = .mfs ∨ f.earnerSsn = false then 0
  else max 0 (min (max 0 h.qualifiedOvertime) (overtimeCap h.filing) - tipsReduction h.filing m)

/-! ## §163(h)(4) qualified passenger vehicle loan interest (Pub. L. 119-21 §70203) -/

/-- §163(h)(4)(C)(ii)(I): "$100,000 ($200,000 in the case of a joint return)". No joint-return requirement, so a
separate return uses $100,000. -/
def carThreshold : Filing → Int
  | .mfj => 200000
  | _ => 100000

/-- §163(h)(4)(C)(ii)(I): "$200 for each $1,000 (or portion thereof)". Schedule 1-A line 28: "increase the result
to the next higher whole number". -/
def carReduction (filing : Filing) (m : Int) : Int := 200 * ((max 0 (m - carThreshold filing) + 999) / 1000)

/-- §163(h)(4)(C)(i) $10,000 per return, (C)(ii), (B)(iii) VIN. The interest is taken as given (the vehicle, lien,
date, U.S.-assembly and related-party conditions of (B), (D), (E) are not modelled). -/
def carLoanDeduction (h : Household) (m : Int) (f : Facts := {}) : Int :=
  if f.vinReported = false then 0
  else max 0 (min (max 0 h.carLoanInterest) 10000 - carReduction h.filing m)

/-! ## Itemized deductions -/

/-- Y2026: §164(b)(7)(A)(ii) (Pub. L. 119-21 §70120): "in the case of any taxable year beginning in calendar year 2026,
$40,400". -/
def saltBase : Int := 40400

/-- §164(b)(7)(B)(ii)(I): threshold $500,000; (B)(i) "half the threshold amount in the case of a married individual
filing a separate return". -/
def saltThreshold : Filing → Int
  -- Y2026: §164(b)(7)(B)(ii)(II): "in the case of any taxable year beginning in calendar year 2026, $505,000"
  | .mfs => 252500
  | _ => 505000

/-- §164(b)(7)(B)(i), (iii): the applicable limitation amount, "reduced by 30 percent of the excess (if any)" of MAGI
over the threshold, but "not ... less than $10,000". Schedule A instructions 2025, SALT worksheet lines 1–9. -/
def saltLimitAmount (filing : Filing) (m : Int) : Int :=
  max 10000 (saltBase - roundDollar (3 * max 0 (m - saltThreshold filing)) 10)

/-- §164(b)(6)(B): taxes "shall not exceed the applicable limitation amount (half the applicable limitation amount in
the case of a married individual filing a separate return)". The halving comes after the reduction and the $10,000
floor, so for a separate return the cap falls by 15% (not 30%) of the excess and bottoms out at $5,000 at MAGI
$350,000. Worksheet line 10 halves line 9 in exactly this order. -/
def saltCap (filing : Filing) (m : Int) : Int :=
  if filing = .mfs then roundDollar (saltLimitAmount filing m) 2 else saltLimitAmount filing m

/-- §164(a)(1)–(3), (b)(5) taxes paid, capped by §164(b)(6)(B). (Foreign real property tax, (b)(6)(A), and
trade-or-business taxes are outside `Household.stateLocalTaxes`.) -/
def saltDeduction (h : Household) (m : Int) : Int := min (max 0 h.stateLocalTaxes) (saltCap h.filing m)

/-- §163(h)(2)(D), (3): qualified residence interest, taken as given (the $750,000 acquisition-debt limit of
§163(h)(3)(F) is not modelled). -/
def mortgageDeduction (h : Household) : Int := max 0 h.mortgageInterest

/-- §170(b)(1)(G)(i) as in force for 2025 (the pre-Pub. L. 119-21 text; the 2025 Act's rewrite of (G)(i), the new
0.5% floor (b)(1)(I) and the §170(p) increase all apply only to years after 2025, §70424(b), §70425(c)): cash to a
(b)(1)(A) organization may not exceed "60 percent of the taxpayer's contribution base", the contribution base being
AGI (§170(b)(1)(H), NOL carrybacks ignored). Carryovers (§170(d)) are not modelled. -/
def charityDeduction (h : Household) (agi : Int) : Int :=
  -- Y2026: 170(b)(1)(I) (Pub. L. 119-21 70425): allowed "only to the extent that the aggregate of such contributions
  -- exceeds 0.5 percent of the taxpayer's contribution base" (itemizers; see nonItemizerCharity26)
  max 0 (min (max 0 h.charitableCash) (max 0 (roundDollar (60 * agi) 100)) - roundDollar (5 * max 0 agi) 1000)

/-- §213(a): medical expenses "to the extent that such expenses exceed 7.5 percent of adjusted gross income".
Copied literally: with a negative AGI the floor is negative (see `Properties.medical_exceeds_expenses`). -/
def medicalDeduction (h : Household) (agi : Int) : Int :=
  max 0 (max 0 h.medicalExpenses - roundDollar (75 * agi) 1000)

/-- §63(d): itemized deductions — those allowed by the chapter other than above-the-line deductions and those listed
in §63(b) (so the §151, §199A, §224, §225 and §163(h)(4) deductions are not itemized). §68 does not apply in 2025: the
pre-2025-Act §68(f) suspended it for 2018–2025, and the new §68 (2/37 limitation) applies after 2025. -/
def itemized (h : Household) (agi : Int) (f : Facts := {}) : Int :=
  let i := saltDeduction h (magi agi f) + mortgageDeduction h + charityDeduction h agi + medicalDeduction h agi
  -- Y2026: 68(a) (Pub. L. 119-21 70111): reduced by 2/37 of the lesser of the itemized deductions or the taxable
  -- income increased by them above the start of the 37 % bracket (640,600; 768,700 joint; 384,350 separate). The
  -- 199A deduction is not subtracted from that base (it depends on taxable income): an itemizer with QBI above the
  -- 37 % start may be reduced slightly too much.
  let m := magi agi f
  let btl := seniorDeduction h m f + tipsDeduction h m f + overtimeDeduction h m f + carLoanDeduction h m f
  let top := match h.filing with | .mfj | .qss => 768700 | .mfs => 384350 | _ => 640600
  i - roundDollar (2 * min i (max 0 (agi - btl - top))) 37

/-- §63(b)(4): the §170(p) deduction for non-itemizers. In force for 2025 is the text before Pub. L. 119-21 §70424,
which allowed it only "In the case of any taxable year beginning in 2021"; the $1,000/$2,000 version starts in 2026.
So it is zero for 2025 (the consolidated text, read without its notes, wrongly suggests otherwise). -/
def nonItemizerCharity (_h : Household) : Int := 0

/-- Y2026: 170(p) as amended by Pub. L. 119-21 70424 (taxable years after 2025): a household that does not itemize
deducts its cash gifts to (b)(1)(A) organizations "not in excess of $1,000 ($2,000 in the case of a joint return)",
with the 60 % limit of (b)(1)(G). The 0.5 % floor of (b)(1)(I) does not apply: 170 (p) counts the cash contributions
"determined without regard to subsections (b)(1)(G)(ii), (b)(1)(I), and (d)(1)" (united-states-law title-26/170.md,
commit 85c96ffa7903; RESEARCH_ERRATA 2026-11-22, reviewer C; builder 2 reverted its us_patch26_170p.py). -/
def nonItemizerCharity26 (h : Household) (agi : Int) : Int :=
  -- Y2026: no (b)(1)(I) floor on the 170(p) deduction (170 (p) parenthetical)
  min (if h.filing = .mfj then 2000 else 1000) (min (max 0 h.charitableCash) (max 0 (roundDollar (60 * agi) 100)))

/-! ## §63(e) the deduction taken, and the §63(b) deductions taken by everyone -/

/-- §63(e)(1): itemized deductions are allowed only on election; absent an explicit choice the household takes the
larger (which is what minimises taxable income, since all other terms are the same either way). -/
def deduction (h : Household) (agi : Int) (f : Facts := {}) : Int :=
  match f.electItemize with
  | some true => itemized h agi f
  -- Y2026: a non-itemizer also deducts nonItemizerCharity26 (170(p), 63(b)(4))
  | some false => standardDeduction h f + nonItemizerCharity26 h agi
  | none => max (standardDeduction h f + nonItemizerCharity26 h agi) (itemized h agi f)

/-- §63(b)(2), (5), (6), (7) and, for itemizers, §63(a) with §63(d)(2): the senior, tips, overtime and car-loan
deductions are subtracted whether or not the household itemizes (Schedule 1-A, Form 1040 line 13b). -/
def belowTheLine (h : Household) (agi : Int) (f : Facts := {}) : Int :=
  let m := magi agi f
  seniorDeduction h m f + tipsDeduction h m f + overtimeDeduction h m f + carLoanDeduction h m f

/-- Taxable income before the §199A deduction (Form 8995 line 11: Form 1040 line 11 minus lines 12e and 13b). -/
def taxableBeforeQbi (h : Household) (agi : Int) (f : Facts := {}) : Int :=
  agi - deduction h agi f - belowTheLine h agi f - nonItemizerCharity h

/-! ## §199A qualified business income deduction (2025 law) -/

/-- §199A(e)(2): threshold amount for 2025, $197,300 ($394,600 joint) — Rev. Proc. 2024-40 §3.27; Form 1040
instructions 2025, line 13a; Form 8995 instructions 2025. The statute's base is "$157,500 (200 percent of such amount in
the case of a joint return)", so a separate return uses $197,300. -/
def qbiThreshold : Filing → Int
  -- Y2026: Rev. Proc. 2025-32 4.26: $403,500 joint, $201,750 others
  -- A1 law fix (2026-12-11): Rev. Proc. 2025-32 § 4.26 table: "Married Individuals Filing Separate $201,775 $276,775
  -- Returns" (threshold, end of the phase-in range); the separate-return threshold is $201,775, not $201,750.
  | .mfj => 403500
  | .mfs => 201775
  | _ => 201750

/-- §199A(b)(3)(B), (d)(3) as in force for 2025: phase-in range "$50,000 ($100,000 in the case of a joint return)".
Pub. L. 119-21 §70105(a) widens it to $75,000/$150,000 only for years after 2025 (§70105(c)). Form 8995 instructions
2025 give the 2025 ends $247,300 / $494,600. -/
def qbiRange : Filing → Int
  -- Y2026: 199A(b)(3)(B), (d)(3) as amended by Pub. L. 119-21 70105(a): $75,000 ($150,000 joint)
  | .mfj => 150000
  | _ => 75000

/-- §199A(d)(3)(B): the SSTB applicable percentage, applied to an amount `x` (QBI, W-2 wages or UBIA): 100% reduced
by the ratio of (taxable income − threshold) to the range; zero at or beyond the end of the range. -/
def sstbShare (filing : Filing) (ti x : Int) : Int :=
  if ti ≤ qbiThreshold filing then x
  else if ti < qbiThreshold filing + qbiRange filing then
    x * (qbiThreshold filing + qbiRange filing - ti) / qbiRange filing
  else 0

/-- §199A(b)(3): how the wage/property limit applies at taxable income `ti`, given (2)(A) amount `a` and (2)(B) amount
`b`. (3)(A): at or below the threshold "without regard to subparagraph (B)"; (3)(B): inside the range, if `b < a`,
"without regard to subparagraph (B)" and reducing `a` by (a − b) × (ti − threshold) / range; beyond, the lesser. -/
def qbiPhase (filing : Filing) (ti a b : Int) : Int :=
  if ti ≤ qbiThreshold filing then a
  else if ti ≤ qbiThreshold filing + qbiRange filing ∧ b < a then
    a - roundDollar ((a - b) * (ti - qbiThreshold filing)) (qbiRange filing)
  else min a b

/-- §199A(b)(2) for one qualified trade or business: (A) 20% of QBI; (B) the greater of 50% of W-2 wages or 25% of
W-2 wages plus 2.5% of UBIA; phased in by `qbiPhase`. -/
def qbiComponent (filing : Filing) (ti qbi w2 ubia : Int) : Int :=
  qbiPhase filing ti (roundDollar (20 * qbi) 100)
    (max (roundDollar (50 * w2) 100) (roundDollar (25 * w2) 100 + roundDollar (25 * ubia) 1000))

/-- §199A(a): the lesser of (1) the combined QBI amount and (2) 20% of the excess (if any) of taxable income
(computed without the §199A deduction, (e)(1)) over net capital gain. A combined loss gives no deduction (it carries
forward under (c)(2); Form 8995 line 16). REIT/PTP amounts, cooperatives (b)(7), (g), several businesses and loss
carryforwards are not modelled. The §199A(i) $400 minimum deduction (Pub. L. 119-21 §70105(b)) starts in 2026. -/
def qbiDeduction (h : Household) (taxableBeforeQbi netCapGain : Int) (f : Facts := {}) : Int :=
  let q := if f.qbiSstb then sstbShare h.filing taxableBeforeQbi h.qbi else h.qbi
  let w := if f.qbiSstb then sstbShare h.filing taxableBeforeQbi f.qbiW2Wages else f.qbiW2Wages
  let u := if f.qbiSstb then sstbShare h.filing taxableBeforeQbi f.qbiUbia else f.qbiUbia
  let d := max 0 (min (qbiComponent h.filing taxableBeforeQbi q w u)
    (roundDollar (20 * max 0 (taxableBeforeQbi - netCapGain)) 100))
  -- Y2026: 199A(i) (Pub. L. 119-21 70105(b); Rev. Proc. 2025-32 4.26): the greater of the deduction or $400 when the QBI of
  -- the active trades (the adapter's sole proprietorship) is at least $1,000
  if 1000 ≤ h.activeQbi.getD h.qbi then max 400 d else d -- IRC199A(i)(2)(A)-(B),2026: "active qualified trades or businesses"

/-- §1(h)(3), (11): net capital gain (net long-term gain less net short-term loss) plus qualified dividends — the
§199A(a)(2)(B) amount, which Form 8995 line 12 takes as qualified dividends plus net capital gain. -/
def netCapitalGain (h : Household) : Int :=
  max 0 (h.longTermGains + min 0 h.shortTermGains) + max 0 h.qualifiedDividends

/-- §63(a)/(b): taxable income. Form 1040 line 15 enters zero if the result is negative (the statute itself lets
taxable income be negative, which matters only for net operating losses, not modelled). -/
def taxableIncome (h : Household) (agi : Int) (f : Facts := {}) : Int :=
  let t := taxableBeforeQbi h agi f
  max 0 (t - qbiDeduction h t (netCapitalGain h) f)

/-! ## Tests against official 2025 IRS material -/

section Tests

private def p (age : Nat) (blind : Bool := false) : Person := { age := age, blind := blind }

-- Form 1040 instructions 2025, Standard Deduction Chart for Most People (line 12e) / Pub. 501 (2025) Table 6.
-- Pub. 501 (2025) p. 24, Example 1: joint, both under 65, not blind: $31,500.
-- Pub. 501 (2025) p. 24, Example 2: same, one spouse blind: $33,100.
-- Pub. 501 (2025) p. 24, Example 3: joint, both over 65: $34,700.
-- Form 1040 instructions 2025 p. 35, chart for people born before 2 January 1961 or blind.
-- Chart footnote: MFS may check the spouse's boxes if the spouse had no income and is nobody's dependent.
-- Pub. 501 (2025) p. 23 "Persons not eligible": MFS whose spouse itemizes has a zero standard deduction.
-- Pub. 501 (2025) p. 24, Dependents Example 1: single, 16, wages $150, interest $780: $1,350.
-- Example 2: MFS dependent, 22, wages $3,800, interest $1,500, spouse does not itemize: $4,250.
-- Example 3: single dependent, 18 and blind, wages $2,900, interest $1,300: $3,350 + $2,000 = $5,350.
-- Example 4: single dependent, 18, wages $7,000, business loss $3,000, interest $500: $4,450.
-- Pub. 501 (2025) p. 24 "but not more than the regular standard deduction amount, generally $15,750".
-- Schedule 1-A instructions 2025 p. 110 and Pub. 501 (2025): seniors' maximum $6,000 per person, $12,000 if both
-- spouses on a joint return qualify; reduced above $75,000 / $150,000 MAGI.
-- "If married, you must file jointly to claim this deduction" (Schedule 1-A Part V caution).
-- Schedule 1-A Part V caution: a valid SSN is required.
-- Schedule 1-A instructions 2025 p. 107-108, overtime Examples 1-5 (premium portion).
-- Schedule 1-A instructions p. 101: "$25,000 ... regardless of your filing status"; combined, not per spouse.
-- Schedule 1-A instructions p. 105 tip Examples 1–3 (net-income limit) give line-5 amounts $500, $1,000, $1,500;
-- with MAGI below $150,000 the deduction equals line 5.
-- Schedule 1-A line 15: overtime cap $12,500 ($25,000 MFJ).
-- Schedule 1-A line 24: car loan interest cap $10,000.
-- Schedule A instructions 2025, line 5e: MAGI ≤ $500,000 ($250,000 MFS): smaller of line 5d or $40,000 ($20,000).
-- SALT worksheet line 1 "No" branch: line 5d ≤ $10,000 ($5,000 MFS) is never limited, at any MAGI.
-- Pub. 526 (2025) p. 28–29, carryover Example 1: AGI $20,000, cash $9,500 + $1,000 carryover = $10,500 < $12,000.
-- Pub. 526 (2025) p. 29, Example 2: AGI $24,000, cash $6,000 "fully deductible ... less than $14,400".
-- Form 8995 instructions 2025 p. 2 (Exceptions 1–2): SSTB fully counted up to $197,300 / $394,600, phased out up to
-- $247,300 / $494,600.
end Tests

end TaxCode26.Individual.B

-- B5 statute tests: begin (dollars, 2026; expected values by arithmetic from the anchored amounts (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (26 U.S.C. § 63 (c) (2) with Rev. Proc. 2025-32 § 4.14 (1): basic standard deduction $32,200 (joint / surviving spouse), $24,150 (head of household), $16,100 (others), via anchor anchor_TaxCode26_Individual_B_basicStandard_2026)
#guard TaxCode26.Individual.B.standardDeduction { filing := .single, head := ⟨40, false⟩ } == 16100
#guard TaxCode26.Individual.B.standardDeduction { filing := .mfj, head := ⟨40, false⟩, spouse := some ⟨40, false⟩ } == 32200
#guard TaxCode26.Individual.B.standardDeduction { filing := .hoh, head := ⟨40, false⟩ } == 24150
#guard TaxCode26.Individual.B.standardDeduction { filing := .mfs, head := ⟨40, false⟩ } == 16100
-- provenance: statute (26 U.S.C. § 63 (c) (5), Rev. Proc. 2025-32 § 4.14 (2): a dependant's basic standard deduction "shall not exceed the greater of" $1,350 or $450 plus earned income, via anchor anchor_TaxCode26_Individual_B_dependent_2026): earned income 0 / 899 / 901 / 5,000 / 20,000
#guard TaxCode26.Individual.B.standardDeduction { filing := .single, head := ⟨17, false⟩, canBeClaimedAsDependent := true } == 1350
#guard TaxCode26.Individual.B.standardDeduction { filing := .single, head := ⟨17, false⟩, canBeClaimedAsDependent := true, wages := 899 } == 1350
#guard TaxCode26.Individual.B.standardDeduction { filing := .single, head := ⟨17, false⟩, canBeClaimedAsDependent := true, wages := 901 } == 1351
#guard TaxCode26.Individual.B.standardDeduction { filing := .single, head := ⟨17, false⟩, canBeClaimedAsDependent := true, wages := 5000 } == 5450
#guard TaxCode26.Individual.B.standardDeduction { filing := .single, head := ⟨17, false⟩, canBeClaimedAsDependent := true, wages := 20000 } == 16100
-- provenance: statute (26 U.S.C. § 63 (c) (3), (f), Rev. Proc. 2025-32 § 4.14 (3): additional amount $1,650 per box (aged 65 or blind), $2,050 if unmarried, via anchor anchor_TaxCode26_Individual_B_additionalUnit_2026): single aged 65, single aged 65 and blind, joint return with both spouses 65, head of household aged 70
#guard TaxCode26.Individual.B.standardDeduction { filing := .single, head := ⟨65, false⟩ } == 18150
#guard TaxCode26.Individual.B.standardDeduction { filing := .single, head := ⟨65, true⟩ } == 20200
#guard TaxCode26.Individual.B.standardDeduction { filing := .mfj, head := ⟨66, false⟩, spouse := some ⟨65, false⟩ } == 35500
#guard TaxCode26.Individual.B.standardDeduction { filing := .hoh, head := ⟨70, false⟩ } == 26200
-- B5 statute tests: end

-- B7 statute tests: begin (dollars, taxable year 2026; expected values by arithmetic from the anchored Rev. Proc. 2025-32 amounts (UsGlobal/Anchors.lean) and the quoted IRC provisions; not the model's output)
section B7Std
open TaxCode26.Individual
/- IRC § 63 (c) (2) with Rev. Proc. 2025-32 § 4.14 (1) (2026): $32,200 joint return or surviving spouse, $24,150 head of
   household, $16,100 any other case. § 63 (c) (5) (Rev. Proc. 2025-32 § 4.14 (2)): a dependent's basic standard deduction
   is at most the greater of $1,350 or $450 plus earned income: wages 0 -> 1,350; 5,000 -> 5,450; 20,000 -> 20,450,
   capped at the basic 16,100. § 63 (f) (Rev. Proc. 2025-32 § 4.14 (3)): $1,650 for each 65-or-older or blind box,
   $2,050 if unmarried: single 70 -> 2,050; single 70 and blind -> 4,100; joint 70 / 68 -> 3,300; head of household 66
   -> 2,050; separate return 70 -> 1,650; single 40 -> 0. -/
-- provenance: statute (IRC § 63 (c) (2), Rev. Proc. 2025-32 § 4.14 (1), via anchor anchor_TaxCode26_Individual_B_basicStandard_2026)
#guard TaxCode26.Individual.B.basicStandardFor { filing := .single, head := ⟨40, false⟩ } == 16100
#guard TaxCode26.Individual.B.basicStandardFor { filing := .mfj, head := ⟨40, false⟩, spouse := some ⟨40, false⟩ } == 32200
#guard TaxCode26.Individual.B.basicStandardFor { filing := .qss, head := ⟨40, false⟩ } == 32200
#guard TaxCode26.Individual.B.basicStandardFor { filing := .hoh, head := ⟨40, false⟩ } == 24150
#guard TaxCode26.Individual.B.basicStandardFor { filing := .mfs, head := ⟨40, false⟩ } == 16100
-- provenance: statute (IRC § 63 (c) (5), Rev. Proc. 2025-32 § 4.14 (2), via anchor anchor_TaxCode26_Individual_B_dependent_2026)
#guard [0, 5000, 20000].map (fun w => TaxCode26.Individual.B.basicStandardFor { filing := .single, head := ⟨17, false⟩, canBeClaimedAsDependent := true, wages := w }) == [1350, 5450, 16100]
-- provenance: statute (IRC § 63 (f), Rev. Proc. 2025-32 § 4.14 (3), via anchor anchor_TaxCode26_Individual_B_additionalUnit_2026)
#guard TaxCode26.Individual.B.additionalStandard { filing := .single, head := ⟨70, false⟩ } == 2050
#guard TaxCode26.Individual.B.additionalStandard { filing := .single, head := ⟨70, true⟩ } == 4100
#guard TaxCode26.Individual.B.additionalStandard { filing := .mfj, head := ⟨70, false⟩, spouse := some ⟨68, false⟩ } == 3300
#guard TaxCode26.Individual.B.additionalStandard { filing := .hoh, head := ⟨66, false⟩ } == 2050
#guard TaxCode26.Individual.B.additionalStandard { filing := .mfs, head := ⟨70, false⟩ } == 1650
#guard TaxCode26.Individual.B.additionalStandard { filing := .single, head := ⟨40, false⟩ } == 0
end B7Std
-- B7 statute tests: end

-- B9 statute tests: begin (SALT cap 2026, wrong-number detection)
/- B9 (dollars, 2026): IRC § 164 (b)(6)(B) (half for a married individual filing separately) and (7) (law/usc26_164_olrc_
20261211.txt): applicable limitation amount "$40,400" for 2026, "reduced by 30 percent of the excess ... of ... modified
adjusted gross income over the threshold amount (half the threshold amount ... separate return)", threshold "$505,000",
"not ... less than $10,000": single 600,000 -> 40,400 - 28,500 = 11,900; 605,000 -> 10,400; 700,000 -> 10,000; 505,000 ->
40,400; 612,345 -> 10,000; joint 600,000 -> 11,900; separate 252,500 -> 20,200; 300,000 -> (40,400 - 14,250) / 2 = 13,075;
500,000 -> 10,000 / 2 = 5,000. -/
-- provenance: statute (IRC § 164 (b)(6)(B), (7)(A)(ii), (B), law/usc26_164_olrc_20261211.txt, via anchors anchor_TaxCode26_Individual_B_saltBase / anchor_TaxCode26_Individual_B_saltThreshold)
#guard [(TaxCode26.Individual.Filing.single, 600000, 11900), (.single, 605000, 10400), (.single, 700000, 10000), (.single, 505000, 40400),
    (.single, 612345, 10000), (.mfj, 600000, 11900), (.mfs, 252500, 20200), (.mfs, 300000, 13075), (.mfs, 500000, 5000)].all fun (f, m, cap) =>
  TaxCode26.Individual.B.saltCap f m == cap
-- B9 statute tests: end

-- B9 statute tests: begin (QBI component 2026, wrong-number detection)
/- B9 (dollars, 2026): IRC § 199A (b)(2), (3) with Rev. Proc. 2025-32 § 4.26 (law/rp-25-32.txt: threshold $201,750 ($403,500
joint), phase-in range to $276,750 ($553,500)): QBI 123,457, W-2 wages 40,000, UBIA 500,000: below the threshold 20 % =
24,691.40 -> 24,691 (single 150,000; joint 400,000); above the range the lesser of that and the greater of 50 % x 40,000 =
20,000 and 25 % x 40,000 + 2.5 % x 500,000 = 22,500 -> 22,500 (single 276,751 and 300,000; joint 553,501). -/
-- provenance: statute (IRC § 199A (b)(2)-(3), (e)(2), Rev. Proc. 2025-32 § 4.26, law/rp-25-32.txt, via anchor anchor_TaxCode26_B_qbi_2026)
#guard [(TaxCode26.Individual.Filing.single, 150000, 24691), (.mfj, 400000, 24691), (.single, 276751, 22500), (.single, 300000, 22500), (.mfj, 553501, 22500)].all fun (f, ti, d) =>
  TaxCode26.Individual.B.qbiComponent f ti 123457 40000 500000 == d
-- B9 statute tests: end
