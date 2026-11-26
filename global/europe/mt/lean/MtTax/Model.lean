import MtTax.Params

/-!
# Malta YA 2026: the computation

* Unit (ITA art. 49): a married couple living together is charged as one, on the married table (art. 56(1)(a)).
  The responsible spouse may elect (art. 50) "that the tax on the chargeable income in respect of such income
  derived by the other spouse be computed separately": each spouse's income from employment, trade and pension is
  then charged on art. 56(1)(b) (single, or parent where "a parent maintained under his or her custody a child");
  all other income (interest declared, rent, dividends declared) "shall be aggregated with the total income of the
  spouse having the higher income" (art. 50(1) proviso). Input field `mtSeparate` (default false).
* Unmarried adult: single table; with a child ≤ 18 the parent table; a lone parent who meets art. 56(1)(b)
  proviso (a)/(b) (sole custody, sole children's-allowance beneficiary, no maintenance from and not living with the
  other parent) qualifies for the special computation. For income 2022 through 2026 the ordinary parent table
  applies unless `mtLoneParentConditions` is true. Two unmarried adults: parent table each if children.
* In 2025 and 2026 ordinary interest enters the scale. Only identified art. 41 receipts use art. 33;
  an effective gross-payment election restores ordinary assessment (arts. 34–36). Dividends from listed Maltese
  shares carry 35 % company tax (art. 56(6), 59) and are not declared by default (no further tax); with
  `mtDividendsDeclared` the gross (net / 0.65) is charged and the 35 % credit set off and refunded (art. 31,
  ITMA art. 48; art. 12(1)(c)(iii) exemption does not apply to listed holdings under 0.5 %: its proviso).
  Gains on listed shares: not chargeable (art. 5(6)(b)). Rent: normal rates by default; `mtRentFinal` = 15 % of
  gross, final (art. 31D).
* Part-time work (art. 90A, S.L. 123.39): field `mtPartTime1` / `mtPartTime2` = the part of that adult's wages
  that is registered part-time work; 10 % final up to €10,000, the rest at normal rates; only if the adult has
  other registered full-time employment or taxable pension income, or (2025/26) qualifying instruction or
  apprenticeship, personally or through a cohabiting spouse (art. 90A(9)). Declaring all own part-time
  income on the ordinary return under art. 90A(2) restores the ordinary computation.
* Credits: personal retirement scheme 25 % of contributions, max €750 per person (S.L. 123.163 r. 8),
  `pensionContributions` split equally between spouses.
* Class One (employees) and Class Two (self-occupied) contributions: weekly, SSA Tenth Schedule; Children's
  Allowance: SSA art. 76, Fourteenth Schedule Part VI, children under 16, household income net of contributions.
-/

namespace MtTax
open TaxKernel

/-- Which art. 56(1) table. -/
inductive Table where
  | married | single | parent
  deriving Repr, DecidableEq, Inhabited

def Table.name : Table → String
  | .married => "married (art. 56(1)(a))"
  | .single => "single (art. 56(1)(b))"
  | .parent => "parent (art. 56(1)(b) last proviso)"

def Table.sched : Table → Schedule
  | .married => marriedSched
  | .single => singleSched
  | .parent => parentSched

def Table.divThreshold : Table → Int
  | .married => divThresholdMarried
  | .single => divThresholdSingle
  | .parent => divThresholdParent

/-- Tax in cents on chargeable income `x` (whole euros) by a table: ticks are euro × bp, 1 cent = 100 ticks. -/
def taxCents (t : Table) (x : Int) : Int := t.sched.ticks (pos x) / 100

/-- Tax in cents for income year `y`: YA 2026 tables from income 2025; for income 2022-2024 (YA 2023-2025) the
pre-Act IX of 2025 tables (`marriedYA2025`, `singleYA2025`, `parentYA2025`, Params). -/
def taxCentsY (y : Nat) (t : Table) (x : Int) : Int :=
  if y ≥ 2025 then taxCents t x
  else match t with
    | .married => marriedYA2025 (pos x)
    | .single => singleYA2025 (pos x)
    | .parent => parentYA2025 (pos x)

/-! ### Income of 2026 (YA 2027): art. 56(1) as amended by Act III of 2026 (NVG fix, 2026-11-25)
Read in malta-law HEAD `cap/123/56.md` (legislation.mt consolidation; heading "**Applicable from the year of assessment
2027. Vide Article 13(2) of Act III of 2026"). Art. 56(1)(a): (i) married couple 15,000 / 23,000 / 60,000 (unchanged);
(ii) with a child 17,500 / 26,500 / 60,000, subtract 2,625 / 5,275 / 11,275; (iii) with at least two children 22,500 /
32,000 / 60,000, subtract 3,375 / 6,575 / 12,575. Art. 56(1)(b): (i) single 12,000 / 16,000 / 60,000 (unchanged);
(ii) parent 13,000 / 17,500 (unchanged) "unless the provisions of sub-paragraphs (iii), (iv) or (v) apply"; (iii) sole
custody: "unless that individual qualifies for a more beneficial tax rate in accordance with sub-paragraphs (iv) or (v),
in accordance with the table set out in paragraph (a)(i)"; (iv) parent, one child 14,500 / 21,000 / 60,000, subtract
2,175 / 4,275 / 10,270 (as printed: 5 euros less than continuity at 60,000); (v) parent, at least two children 18,500 /
25,500 / 60,000, subtract 2,775 / 5,325 / 11,325. The nationality conditions of (a)(ii)(B), (iii)(B), (b)(iv)(B),
(v)(B) (EU/EEA national or long-term resident) are taken as met. -/
def married1YA2027 : Int → Int := formulaCents 17500 26500 60000 2625 5275 11275
def married2YA2027 : Int → Int := formulaCents 22500 32000 60000 3375 6575 12575
def parent1F2027 : Int → Int := formulaCents 14500 21000 60000 2175 4275 10270
def parent2F2027 : Int → Int := formulaCents 18500 25500 60000 2775 5325 11325

/-- Tax in cents for income year `y` with `kids` qualifying children; `couple`: a married couple's joint computation.
Income years to 2025: `taxCentsY` unchanged. From 2026: the tables of Act III of 2026. -/
def taxCentsYK (y : Nat) (couple : Bool) (kids : Nat) (t : Table) (x : Int) : Int :=
  if y < 2026 then taxCentsY y t x
  else
    let x := pos x
    let par : Int := if kids ≥ 2 then parent2F2027 x else if kids = 1 then parent1F2027 x else taxCents .parent x
    match t with
    | .single => taxCents .single x
    | .parent => par
    | .married =>
      if couple then (if kids ≥ 2 then married2YA2027 x else if kids = 1 then married1YA2027 x else taxCents .married x)
      else if kids = 0 then taxCents .married x else min (taxCents .married x) par

theorem taxCentsYK_2025 (couple : Bool) (kids : Nat) (t : Table) (x : Int) :
    taxCentsYK 2025 couple kids t x = taxCentsY 2025 t x := by simp [taxCentsYK]
-- continuity of the new tables at their inner limits, and the printed 35 % line of (b)(iv)
#guard married1YA2027 26500 == 135000 && 15 * 26500 - 262500 == 135000 && married1YA2027 60000 == 972500
#guard married2YA2027 32000 == 142500 && 15 * 32000 - 337500 == 142500 && married2YA2027 60000 == 842500
#guard parent1F2027 21000 == 97500 && 15 * 21000 - 217500 == 97500 && parent1F2027 59999 == 1072475 && parent1F2027 60001 == 1073035
#guard parent2F2027 25500 == 105000 && 15 * 25500 - 277500 == 105000 && parent2F2027 60000 == 967500
#guard taxCentsYK 2026 true 0 .single 325773 == 35 * 325773 - 940000
#guard taxCentsYK 2026 true 2 .married 30000 == 15 * 30000 - 337500 && taxCentsYK 2026 false 1 .married 15000 == 0

/-- Cents to whole euros, nearest (art. 56(19)(b)). -/
def toEuro (cents : Int) : Int := divR .halfUp cents 100

/-! ## Class One and Class Two contributions (cents a week, then a year of 52 contribution weeks in 2025) -/

/-- Born on 31 December 1961 or before: 64 or over at the end of 2025 (age taken at 31 December 2025). -/
def bornBy1961 (age : Nat) : Bool := age ≥ 64

/-- Weekly basic wage in cents, "the weekly equivalent", to the nearest cent. -/
def weeklyCents (annual : Int) : Int := divR .halfUp (annual * 100) 52

/-- Tenth Schedule Part I, the employee's weekly Class One contribution (cents). Nothing on no wages or at 65+
(pension age; EUROMOD CR MT §2.6.2 "National Insurance is due from 16 to 65"). -/
def class1Weekly (age : Nat) (wages : Int) : Int :=
  if wages ≤ 0 ∨ age ≥ 65 ∨ age < 16 then 0
  else
    let w := weeklyCents wages
    if w ≤ c1LowWage then (if age < 18 then c1CatA else c1CatB)
    else min (divR .halfUp (w * c1RateBp) 10000) (if bornBy1961 age then c1MaxOld else c1MaxNew)

/-- Part III, Class Two weekly contribution of a self-occupied person (cents), current-year earnings standing in for
the previous year's. A person who also pays Class One pays at most the Class Two maximum in all (simplification). -/
def class2Weekly (age : Nat) (se c1w : Int) : Int :=
  if se ≤ c2Exempt ∨ age ≥ 65 then 0
  else
    let mx := if bornBy1961 age then c2MaxOld else c2MaxNew
    let raw := if se * 100 < c2LowIncomeCents then c2Min
      else min mx (divR .halfUp (se * 100 * c2RateBp) (10000 * 52))
    max 0 (min raw (mx - c1w))

def class1Params (year : Nat) : SSParams :=
  if year = 2025 then ss2025Class1 else if year = 2026 then ss2026Class1 else ssFor year

/-- Year-aware Class One (income year `y`): the Tenth Schedule of that year (`ssFor`); born on 31 December 1961 or
before = aged `y - 1961` or more at the end of the year. -/
def class1WeeklyY (y : Nat) (age : Nat) (wages : Int) : Int :=
  let p := class1Params y
  if wages ≤ 0 ∨ age ≥ 65 ∨ age < 16 then 0
  else
    let w := weeklyCents wages
    if w ≤ p.lowWage then (if age < 18 then p.catA else p.catB)
    else min (divR .halfUp (w * c1RateBp) 10000) (if age + 1961 ≥ y then p.maxOld else p.maxNew)

/-- Year-aware Class Two (self-occupied), as `class2Weekly` with that year's Part III. -/
def class2WeeklyY (y : Nat) (age : Nat) (se c1w : Int) : Int :=
  let p := ssFor y
  if se ≤ c2Exempt ∨ age ≥ 65 then 0
  else
    let mx := if age + 1961 ≥ y then p.c2MaxOld else p.c2MaxNew
    let raw := if se * 100 < p.c2Low then p.c2Min
      else min mx (divR .halfUp (se * 100 * c2RateBp) (10000 * 52))
    max 0 (min raw (mx - c1w))

theorem class1WeeklyY_examples :
    class1WeeklyY 2025 40 1 = 2218 ∧ class1WeeklyY 2025 40 27679 = 5323 ∧
    class1WeeklyY 2025 64 30000 = 4519 ∧ class1WeeklyY 2025 63 30000 = 5443 ∧
    class1WeeklyY 2022 40 1 = 1828 ∧ class1WeeklyY 2022 40 40000 = 4997 ∧ class1WeeklyY 2023 62 40000 = 3928 ∧ class1WeeklyY 2023 61 40000 = 5160 := by
  decide

structure Social where
  c1 : Int
  c2 : Int
  deriving Repr

def social (a : Adult) : Social :=
  let w1 := class1Weekly a.age a.wages
  let w2 := class2Weekly a.age a.selfEmployment w1
  { c1 := toEuro (52 * w1), c2 := toEuro (52 * w2) }

/-! ### Contribution weeks in a year (improvement round 3)
SSA (Cap. 318) art. 2: "\"contribution year\" means the period starting from the first Monday in January and ending on
the last Sunday before the first Monday in January of the following year"; Class One and
Class Two are weekly contributions (Tenth Schedule, "per week"). A contribution year therefore has 52 or 53 weeks:
53 when the next year's first Monday falls later in January (2024: Monday 1 January 2024 to Sunday 5 January 2025;
also 2018, 2029). Calendar income year `y` is matched with contribution year `y` (they share every Monday but at most
six days). The basic weekly wage stays annual / 52 (`weeklyCents`). -/

/-- Day of the week of 1 January of `y` (0 = Sunday), Gauss's formula. -/
def jan1Dow (y : Nat) : Nat := (1 + 5 * ((y - 1) % 4) + 4 * ((y - 1) % 100) + 6 * ((y - 1) % 400)) % 7
/-- Date in January of the first Monday of `y`. -/
def firstMonday (y : Nat) : Nat := 1 + (8 - jan1Dow y) % 7
def daysIn (y : Nat) : Nat := if (y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0 then 366 else 365
/-- Weeks in contribution year `y`. -/
def contribWeeks (y : Nat) : Int := ((daysIn y - firstMonday y + firstMonday (y + 1)) / 7 : Nat)

theorem contribWeeks_values :
    firstMonday 2024 = 1 ∧ firstMonday 2025 = 6 ∧ firstMonday 2022 = 3 ∧ firstMonday 2023 = 2 ∧
    contribWeeks 2022 = 52 ∧ contribWeeks 2023 = 52 ∧ contribWeeks 2024 = 53 ∧ contribWeeks 2025 = 52 ∧
    contribWeeks 2026 = 52 ∧ contribWeeks 2018 = 53 := by decide

def projectedSocialY (y : Nat) (a : Adult) : Social :=
  let w1 := class1WeeklyY y a.age a.wages
  let w2 := class2WeeklyY y a.age a.selfEmployment w1
  { c1 := toEuro (contribWeeks y * w1), c2 := toEuro (contribWeeks y * w2) }

def socialY (year : Nat) (adult : Adult) : Social :=
  let projected := projectedSocialY year adult
  { projected with c2 := if (year == 2025 || year == 2026) && (adult.age < 16 || projected.c1 > 0)
                         then 0 else projected.c2 }

def class1ElectionReduction (year : Nat) (adult : Adult) (elected : Bool) : Int :=
  let basic := weeklyCents adult.wages
  let schedule := class1Params year
  if elected && year ≥ 2022 && year ≤ 2026 && adult.age ≥ 18 && adult.age < 65 &&
      (adult.selfEmployment == 0 || year == 2025 || year == 2026) && basic ≥ 10 && basic < schedule.lowWage then
    let weeks : Int := contribWeeks year
    toEuro (weeks * schedule.catB) - toEuro (weeks * divR .halfUp basic 10)
  else 0

theorem socialY_2025_c1 (a : Adult) :
    (socialY 2025 a).c1 = toEuro (52 * class1WeeklyY 2025 a.age a.wages) := by
  simp [socialY, projectedSocialY, show contribWeeks 2025 = 52 by decide]

/-! ## Children's Allowance (cents a year) -/

/-- Per child under 16: 6.5 % of (€27,006.12 − reckonable income, floored at €7,741.12), weekly to the cent, never
below the fixed €8.66 a week. -/
def caWeeklyPerChild (incomeEuro : Int) : Int :=
  let inc := max (incomeEuro * 100) caFloor
  if inc > caThreshold then caFixedWeekly
  else max caFixedWeekly (divR .halfUp ((caThreshold - inc) * caRateBp) (10000 * 52))

def childrenAllowance (nUnder16 : Nat) (incomeEuro : Int) : Int :=
  toEuro (52 * caWeeklyPerChild incomeEuro * nUnder16)

/-- Year-aware Children's Allowance (`caFor`). -/
def caWeeklyPerChildCentsY (y : Nat) (incomeCents : Int) : Int :=
  let (th, fl, fx) := caFor y
  let inc := max incomeCents fl
  if inc > th then fx
  else max fx (divR .halfUp ((th - inc) * caRateBp) (10000 * 52))

def caWeeklyPerChildY (y : Nat) (incomeEuro : Int) : Int := caWeeklyPerChildCentsY y (incomeEuro * 100)

/-- Weeks paid in a year (improvement round 6). Table A of the Fourteenth Schedule Part VI is an annual amount ("6.5%
... on difference obtaining between reckonable annual income and" the threshold), paid weekly as a 52nd of it: 52.
Table B, "Fixed Children's Allowance ... €8.66 per week for each such child", is a weekly rate; SSA art. 2 defines the
"benefit year" as "the period starting from the first Monday in January and ending on the last Sunday before the first
Monday in January of the following year", which has 53 weeks in 2024 (`contribWeeks`, same definition). So a child on
the fixed rate gets 53 weekly payments in benefit year 2024; 52 in 2022, 2023 and 2025. -/
def caWeeksPaid (y : Nat) (incomeEuro : Int) : Int :=
  let (_, _, fx) := caFor y
  if caWeeklyPerChildY y incomeEuro = fx then contribWeeks y else 52

def caOrdinaryAssessedCents (year children : Nat) (means : Int) : Int :=
  let weekly := caWeeklyPerChildCentsY year means
  let (_, _, fixed) := caFor year
  let weeks : Int := if weekly = fixed then contribWeeks year else 52
  toEuro (weeks * weekly * children)

def childrenAllowanceY (y : Nat) (nUnder16 : Nat) (incomeEuro : Int) : Int :=
  caOrdinaryAssessedCents y nUnder16 (incomeEuro * 100)

/-- Fourteenth Schedule Part VI note 2 (L.N. 232 of 2023, L.N. 257 of 2023, L.N. 10 of 2025: "An allowance payable to
a household under Table A above, whose annual earnings [2024: income] from employment does not exceed the National
Minimum Wage, may in no case be less than the maximum rate in this Part"). Reading: the household's gross annual
employment earnings against the weekly National Minimum Wage for 18 and over (`nmwWeekly18`) times 52 (the Orders fix
a rate "per week related to a normal working week"; neither the SSA nor the Orders state an annual figure, so a
calendar year's 52 weeks is used); "maximum rate" = the Table A rate at the floor income; Table A applies only when
the reckonable income does not exceed the threshold. -/
def caNmwFloorCentsApplies (y : Nat) (incomeCents employmentCents : Int) : Bool :=
  let (th, _, _) := caFor y
  match nmwWeekly18 y with
  | some w => decide (incomeCents ≤ th) && decide (employmentCents ≤ 52 * w)
  | none => false

def caNmwFloorApplies (y : Nat) (incomeEuro empEarningsEuro : Int) : Bool :=
  caNmwFloorCentsApplies y (incomeEuro * 100) (empEarningsEuro * 100)

def childrenAllowanceAssessedCents (year children : Nat) (means employment : Int) : Int :=
  let weekly := caWeeklyPerChildCentsY year means
  if caNmwFloorCentsApplies year means employment then
    toEuro (52 * max weekly (caWeeklyPerChildCentsY year 0) * children)
  else caOrdinaryAssessedCents year children means

def childrenAllowanceNmw (y : Nat) (nUnder16 : Nat) (incomeEuro empEarningsEuro : Int) : Int :=
  childrenAllowanceAssessedCents y nUnder16 (incomeEuro * 100) (empEarningsEuro * 100)

/-- Above the minimum wage nothing changes. -/
theorem caNmw_above (y : Nat) (n : Nat) (inc emp : Int) (h : caNmwFloorApplies y inc emp = false) :
    childrenAllowanceNmw y n inc emp = childrenAllowanceY y n inc := by
  change caNmwFloorCentsApplies y (inc * 100) (emp * 100) = false at h
  simp [childrenAllowanceNmw, childrenAllowanceAssessedCents, h, childrenAllowanceY]

theorem nmw_annual_values :
    52 * 18283 = (950716 : Int) ∧ 52 * 19273 = (1002196 : Int) ∧ 52 * 21354 = (1110408 : Int) ∧
    52 * 22178 = (1153256 : Int) ∧ 52 * 22944 = (1193088 : Int) := by decide

theorem caWeeksPaid_2025 (inc : Int) : caWeeksPaid 2025 inc = 52 := by
  unfold caWeeksPaid; split <;> simp [show contribWeeks 2025 = 52 by decide]

theorem caY_examples :
    caWeeklyPerChildY 2025 0 = caWeeklyPerChild 0 ∧ caWeeklyPerChildY 2025 30000 = caWeeklyPerChild 30000 ∧
    caWeeklyPerChildY 2025 15000 = caWeeklyPerChild 15000 ∧ caWeeklyPerChildY 2022 30000 = 865 := by decide

/-! ## Income tax -/

/-- A child that makes a parent: "not over 18 years of age" (education to 23 not in the household contract). -/
def qualifyingChildren (c : Canon) : Nat := (c.children.filter (·.age ≤ 18)).length

structure Options where
  separate : Bool := false
  loneParent : Bool := false
  interestDeclared : Bool := false
  dividendsDeclared : Bool := false
  rentFinal : Bool := false
  unlisted : Bool := false
  partTime1 : Int := 0
  partTime2 : Int := 0
  deriving Repr

def options (c : Canon) : Options :=
  { separate := (c.bool? "mtSeparate").getD false
    loneParent := (c.bool? "mtLoneParentConditions").getD (c.year < 2022 || c.year > 2026)
    interestDeclared := (c.bool? "mtInterestDeclared").getD false
    dividendsDeclared := (c.bool? "mtDividendsDeclared").getD false
    rentFinal := (c.bool? "mtRentFinal").getD false
    unlisted := (c.bool? "mtDividendsUnlisted").getD false
    partTime1 := (c.int? "mtPartTime1").getD 0
    partTime2 := (c.int? "mtPartTime2").getD 0 }

/-- The household's income outside earnings that enters a return (euros), and the flat taxes (cents). -/
structure Other where
  declared : Int        -- interest/rent/gross dividends charged at the normal rates
  divCredit : Int       -- cents: the 35 % imputation credit set off (refundable)
  flatCents : Int       -- cents: final taxes (interest 15 %, rent 15 %)
  interestWht : Int
  rentFinal : Int
  divGross : Int
  deriving Repr

def finalInterestSource (receipt : Lean.Json) : Bool :=
  let source := (receipt.getObjVal? "source" >>= Lean.Json.getStr?).toOption.getD ""
  let domestic := ["maltaLicensedBankNonBearerDeposit", "maltaGovernmentOrAgency",
    "maltaStatutoryBody", "domesticPublicIssue"].contains source
  let foreignInstrument := source == "foreignPublicIssue" ||
    (source == "foreignLicensedBankDeposit" && boolField receipt "viaAuthorisedIntermediary")
  let foreignEligible := foreignInstrument &&
    (boolField receipt "article9BQualifyingAsset" || boolField receipt "article9BIncomeAndTransfersDeclared")
  (domestic || foreignEligible) && !boolField receipt "grossElectionEffective" &&
    !boolField receipt "article42Determination"

def finalInterestBase (c : Canon) : Int :=
  let receipts := (arrField c.raw "mtInterestSources").toList
  let amount := fun receipt => intField receipt "amount"
  if receipts.any (fun receipt => amount receipt < 0) || sumInts (receipts.map amount) > c.interest then 0
  else sumInts ((receipts.filter finalInterestSource).map amount)

def other (c : Canon) (o : Options) : Other :=
  let inScope := c.year == 2025 || c.year == 2026
  let finalBase := if o.interestDeclared then 0 else if inScope then finalInterestBase c else c.interest
  let iDecl := (if inScope then pos c.interest else c.interest) - finalBase
  let iWht := finalBase * interestWhtBp / 100
  let rDecl := if o.rentFinal then 0 else c.rentalIncome
  let rFin := if o.rentFinal then c.rentalIncome * rentFinalBp / 100 else 0
  -- gross dividend = net / (1 − 35 %), to the euro; credit = gross − net (art. 31: dividend "to include tax")
  let dGross := if o.dividendsDeclared then divR .halfUp (c.dividends * 10000) (10000 - companyRateBp) else 0
  let dCred := dGross * 35  -- cents: 35 % of the gross (before the art. 12(1)(c)(iii) split)
  { declared := iDecl + rDecl, divCredit := dCred, flatCents := iWht + rFin,
    interestWht := toEuro iWht, rentFinal := toEuro rFin, divGross := dGross }

/-- Part-time 10 % (art. 90A): the qualifying part of `pt` (capped at €10,000) and the tax on it (cents). -/
def partTime (pt wages pension : Int) (spouseQualifies : Bool) : Int × Int :=
  let pt := clamp 0 wages pt
  let own : Bool := decide (wages - pt > 0) || decide (pension > 0)
  if pt > 0 ∧ (own || spouseQualifies) = true then
    let q := min pt partTimeLimitEmployment
    (q, q * partTimeBp / 100)
  else (0, 0)

def partTimeFacts (c : Canon) (index : Nat) : Lean.Json :=
  if c.year == 2025 || c.year == 2026 then ((arrField c.raw "adults")[index]?).getD .null else .null

def partTimeEducation (facts : Lean.Json) : Bool :=
  let status := ((facts.getObjVal? "mtPartTimeStudy").bind Lean.Json.getStr?).toOption
  status == some "fullTimeInstruction" || status == some "qualifyingApprenticeship"

def reportedPartTime (pt : Int) (adult : Adult) (facts : Lean.Json) (spouseQualifies : Bool) : Int × Int :=
  if boolField facts "mtPartTimeOrdinaryReturn" then (0, 0)
  else partTime pt adult.wages adult.pension (partTimeEducation facts ||
    (spouseQualifies && !boolField facts "mtPartTimeFamilyPayer"))

/-- Personal retirement scheme credit (euros) for one person's contributions. -/
def prsCredit (contrib : Int) : Int := min prsCap (pos contrib * prsRateBp / 10000)

/-- ITA art. 12(1)(c)(iii): a dividend from a taxed account other than the final tax account, paid to an individual
whose "chargeable income, excluding such dividend, is equal to or exceeds the relevant threshold", is exempt (and
48(1)(a) ITMA: no refund of the tax on an exempt dividend); below the threshold the part that takes chargeable income
above it is exempt. Not for listed holdings under 0.5 % (its proviso): `unlisted` = false. Returns the taxable part
of the gross dividend `g`. -/
def divTaxable (unlisted : Bool) (tb : Table) (ciExcl g : Int) : Int :=
  if !unlisted then g
  else if ciExcl ≥ tb.divThreshold then 0
  else min g (tb.divThreshold - ciExcl)

/-- Non-refundable credits then refundable dividend credit, all in cents. -/
def afterCredits (taxC prsC divC : Int) : Int := pos (taxC - prsC) - divC

/-- S.L. 123.20 r.2(ii), both assessment years: “disregard any fraction of a Euro being equal to or less
than fifty cents”; only a fraction “exceeding fifty cents” rounds up. Applies to tax due and each set-off. -/
def assessmentCents (amount : Int) : Int := ((pos amount + 49) / 100) * 100

structure Result where
  incomeTaxCents : Int
  progressiveCents : Int
  partTimeCents : Int
  chargeable : List Int
  tables : List Table
  prsUsed : Int
  divTaxable : Int := 0
  assessedDivCredit : Option Int := none
  pensionRebateUsed : Int := 0
  employmentDeduction : Int := 0
  deriving Repr

def pensionInBase (year : Nat) (a : Adult) : Int :=
  if a.age < 61 ∨ a.pension ≤ 0 then a.pension
  else if year = 2025 then max (a.pension / 5) (a.pension - 13309)
  else if year = 2026 then max 0 (a.pension - 37104)
  else a.pension

/-- One adult's earnings that enter the progressive tables, after removing qualifying part-time income. -/
def earn (year : Nat) (a : Adult) (ptq : Int) : Int :=
  a.wages - ptq + a.selfEmployment + pensionInBase year a

/-- S.L. 123.149 rr.2–3. Limits on income from employment per annum: L.N.28/2022 “€10,020”,
4/2023 “€10,535”, 1/2024 “€11,620”, 358/2024 “€12,050”, 279/2025 “€12,445” (income 2022–26).
R.3: “amount determined by deducting” €9,100 (ordinary single, through 2024), €10,500 (ordinary
parent, 2023 and 2024), or €12,000 (ordinary single, 2025–26) from the employment income. -/
def employmentDeduction (c : Canon) (o : Options) (index : Nat) (adult : Adult) (table : Table)
    (partTimeFinal : Int) : Int :=
  let ceiling : Int := match c.year with
    | 2022 => 10020 | 2023 => 10535 | 2024 => 11620 | 2025 => 12050 | 2026 => 12445 | _ => 0
  let base : Int := match table with
    | .single => if c.year < 2025 then 9100 else 12000
    | .parent => if c.year == 2023 || c.year == 2024 then 10500 else ceiling
    | .married => ceiling
  let fees := intField (((arrField c.raw "adults")[index]?).getD .null) "mtDirectorFees"
  let ordinaryInterest := c.interest != 0 && (o.interestDeclared || c.year < 2025 || c.interest != finalInterestBase c)
  if adult.wages > ceiling || adult.wages ≤ base || fees != 0 || partTimeFinal != 0 ||
     adult.selfEmployment != 0 || pensionInBase c.year adult != 0 || ordinaryInterest ||
     (!o.rentFinal && c.rentalIncome != 0) || c.dividends != 0 then 0
  else adult.wages - base

def beforePensionRebate (c : Canon) (o : Options) : Result :=
  let oth := other c o
  let kids := qualifyingChildren c
  let settle := (c.year == 2025 || c.year == 2026) && !(c.isCouple && c.married && o.separate)
  let assessed := fun cents => if settle then assessmentCents cents else cents
  -- S.L. 123.163 rr.4,8: “eighteen years of age or over” at payment; “twenty-five percent (25%)” of
  -- qualifying contributions, “may not exceed seven hundred and fifty euro (€750)” per individual.
  let credit := fun (adult : Adult) amount =>
    if (c.year == 2025 || c.year == 2026) && adult.age < 18 then 0
    else if settle then assessmentCents (min (prsCap * 100) (pos amount * prsRateBp / 100))
    else prsCredit amount * 100
  match c.adults with
  | [a, b] =>
    let facts1 := partTimeFacts c 0
    let facts2 := partTimeFacts c 1
    let aq := a.wages - clamp 0 a.wages o.partTime1 > 0 || a.pension > 0 || partTimeEducation facts1
    let bq := b.wages - clamp 0 b.wages o.partTime2 > 0 || b.pension > 0 || partTimeEducation facts2
    let (q1, t1) := reportedPartTime o.partTime1 a facts1 (c.married && bq)
    let (q2, t2) := reportedPartTime o.partTime2 b facts2 (c.married && aq)
    let e1 := earn c.year a q1
    let e2 := earn c.year b q2
    let pc1 := credit a (half1 c.pensionContributions)
    let pc2 := credit b (half2 c.pensionContributions)
    let ptc := t1 + t2
    if c.married && !o.separate then
      let ciX := e1 + e2 + oth.declared
      let dt := divTaxable o.unlisted .married ciX oth.divGross
      let ci := ciX + dt
      let tx := assessed (taxCentsYK c.year true kids .married ci)
      let dc := assessed (dt * 35)
      { incomeTaxCents := afterCredits tx (pc1 + pc2) dc + oth.flatCents + ptc,
        progressiveCents := tx, partTimeCents := ptc, chargeable := [ci], tables := [.married],
        prsUsed := min (pos tx) (pc1 + pc2), divTaxable := dt, assessedDivCredit := some dc }
    else
      -- separate computation (art. 50) or two unmarried adults: each on 56(1)(b); other income with the higher
      -- earner (art. 50(1) proviso; for unmarried adults the contract's investment split would be equal, but the
      -- household totals are attributed the same way so that the two cases compare like with like)
      let tb : Table := if kids > 0 then .parent else .single
      let (cx1, cx2) := if e1 ≥ e2 then (e1 + oth.declared, e2) else (e1, e2 + oth.declared)
      let dt := divTaxable o.unlisted tb (if e1 ≥ e2 then cx1 else cx2) oth.divGross
      let relief1 := employmentDeduction c o 0 a tb q1
      let relief2 := employmentDeduction c o 1 b tb q2
      let (ci1, ci2) := if e1 ≥ e2 then (cx1 - relief1 + dt, cx2 - relief2) else (cx1 - relief1, cx2 - relief2 + dt)
      let x1 := assessed (taxCentsYK c.year true kids tb ci1)
      let x2 := assessed (taxCentsYK c.year true kids tb ci2)
      let dc := assessed (dt * 35)
      let (d1, d2) := if e1 ≥ e2 then (dc, 0) else (0, dc)
      let r1 := afterCredits x1 pc1 d1
      let r2 := afterCredits x2 pc2 d2
      { incomeTaxCents := r1 + r2 + oth.flatCents + ptc, progressiveCents := x1 + x2, partTimeCents := ptc,
        chargeable := [ci1, ci2], tables := [tb, tb],
        prsUsed := min (pos x1) pc1 + min (pos x2) pc2, divTaxable := dt, assessedDivCredit := some dc,
        employmentDeduction := relief1 + relief2 }
  | a :: _ =>
    let (q1, t1) := reportedPartTime o.partTime1 a (partTimeFacts c 0) false
    let tb : Table := if kids > 0 then (if o.loneParent then .married else .parent) else .single
    let relief := employmentDeduction c o 0 a tb q1
    let ciX := earn c.year a q1 + oth.declared - relief
    let dt := divTaxable o.unlisted tb ciX oth.divGross
    let ci := ciX + dt
    let tx := assessed (taxCentsYK c.year false kids tb ci)
    let dc := assessed (dt * 35)
    let pc := credit a c.pensionContributions
    { incomeTaxCents := afterCredits tx pc dc + oth.flatCents + t1, progressiveCents := tx,
      partTimeCents := t1, chargeable := [ci], tables := [tb], prsUsed := min (pos tx) pc, divTaxable := dt,
      assessedDivCredit := some dc, employmentDeduction := relief }
  | [] => { incomeTaxCents := 0, progressiveCents := 0, partTimeCents := 0, chargeable := [], tables := [],
            prsUsed := 0 }

def compute (c : Canon) (o : Options) : Result :=
  let result := beforePensionRebate c o
  let recipients := c.adults.filter fun adult => decide (adult.age ≥ 61 ∧ adult.pension > 0)
  match recipients, result.tables, result.chargeable with
  | [recipient], [table], [chargeable] =>
    let pension := pensionInBase c.year recipient
    let ratePart := fun (base threshold cap : Int) => min cap (pos (base - threshold) * 15)
    let joint := c.married && c.isCouple && !o.separate
    let (first, further) :=
      if c.year == 2025 then
        match table with
        | .single => (ratePart pension 12000 69600, 0)
        | .parent => (ratePart pension 13000 54600, 0)
        | .married =>
          if joint then
            let first := ratePart pension 15000 24600
            (first, min 54000 (pos ((chargeable - 15000) * 15 - first)))
          else (0, 0)
      else if c.year == 2026 && joint && table == .married && qualifyingChildren c == 0 then
        (0, ratePart chargeable 15000 54000)
      else (0, 0)
    if first == 0 && further == 0 then result else
      let assessment := assessmentCents result.progressiveCents
      let prs := min assessment (assessmentCents result.prsUsed)
      let rebate := min (assessment - prs) (assessmentCents first + assessmentCents further)
      let dividendCredit := assessmentCents (result.divTaxable * 35)
      { result with incomeTaxCents := assessment - prs - rebate - dividendCredit +
                       (other c o).flatCents + result.partTimeCents,
                    progressiveCents := assessment, prsUsed := prs, pensionRebateUsed := rebate,
                    assessedDivCredit := some dividendCredit }
  | _, _, _ => result

/-- Income tax in euros (rounded once, on the total). -/
def incomeTax (c : Canon) (o : Options) : Int := toEuro (compute c o).incomeTaxCents

/-- `--euromod` (convention, EUROMOD J2.0+, documented; never statute). EUROMOD Country Report Malta 2021-2024
(Vella Magro, Said, Mifsud, ed. Cruces, JRC141187, 2025), § 2.7.1 "Tax unit (tin_mt)":
(a) "EUROMOD modelling: to establish the unit of taxation, EUROMOD optimises between individual and joint taxation in
the case of married couples ... The more advantageous regime (i.e. the one yielding a lower tax liability) is chosen":
married couples get the lower of the joint and the separate computation (statute: joint unless the art. 50 election is
made; `mtSeparate`).
(b) the same section states the married-rate condition for a widowed or separated parent as "The individual was in
receipt of financial assistance in respect of the maintenance of the said child from the other parent", which a
hypothetical household without maintenance does not meet, so the parent computation applies (`mtLoneParentConditions`
false). The statute says "not in receipt" (art. 56(1)(b) proviso (b)(iii); FINDINGS F10(a)): this reproduces
EUROMOD's documented condition, not the law. -/
def euromodOptions (c : Canon) : Options :=
  let o := { options c with loneParent := false }
  if c.married && c.isCouple then
    { o with separate := decide (incomeTax c { o with separate := true } < incomeTax c { o with separate := false }) }
  else o

def soleJobBelowEight (year : Nat) (household : Canon) (index : Nat) : Bool :=
  let person := ((arrField household.raw "adults")[index]?).getD .null
  match (person.getObjVal? "mtSoleJobWeeklyMinutes").bind Lean.Json.getNat? with
  | .ok minutes => (year == 2025 || year == 2026) && intField person "wages" > 0 && 0 < minutes && minutes < 480
  | .error _ => false

def allowanceAssessment? (household : Canon) : Option (Int × Int) := do
  guard (household.year == 2025 || household.year == 2026)
  let assessment ← (household.raw.getObjVal? "mtChildAllowanceAssessment").toOption
  let amount := fun name => ((assessment.getObjVal? name).bind Lean.Json.getNat?).toOption
  let year ← amount "awardYear"
  guard (year == household.year)
  let means ← amount "reckonableIncomeCents"
  let employment ← amount "employmentIncomeCents"
  return (Int.ofNat means, Int.ofNat employment)

def familyEventGrant? (household : Canon) (child : Lean.Json) : Option (Nat × Nat × Int) := do
  let year := household.year
  guard (year == 2025 || year == 2026)
  let event ← (child.getObjVal? "mtPublicRegistryEvent").toOption
  let number := fun (record : Lean.Json) name => ((record.getObjVal? name).bind Lean.Json.getNat?).toOption
  let text := fun (record : Lean.Json) name => ((record.getObjVal? name).bind Lean.Json.getStr?).toOption
  let kind ← text event "kind"
  guard (kind == "adoption" || (kind == "birth" && number child "age" == some 0))
  guard (number event "eventYear" == some year && number event "registrationYear" == some year &&
    number event "claimYear" == some year)
  let claimant ← number event "claimantParent"
  let order ← number event "registeredOrderForParent"
  guard (claimant > 0 && order > 0)
  let parent ← (arrField household.raw "adults")[claimant - 1]?
  let residence ← number parent "mtContinuousResidenceYearsBeforeClaim"
  let status ← text parent "mtClaimantStatus"
  guard (residence ≥ 10 && (status == "malteseCitizen" || status == "euCitizen" || status == "spouseOfMalteseCitizen"))
  let amount : Int := (if year == 2025 then 500 else 1000) + (if order == 1 then 0 else if order == 2 then 500 else 1000)
  return (claimant, order, amount)

def outWith (args : List String) (c : Canon) : Out :=
  let o := if args.contains "--euromod" then euromodOptions c else options c
  let r := compute c o
  let oth := other c o
  let ss := c.adults.map (projectedSocialY c.year)
  let ordinaryC1 := sumInts (ss.map (·.c1))
  let elections := (arrField c.raw "adults").map (fun person => boolField person "mtInsurablePartTimeElection")
  let current := c.adults.zipIdx.map fun (adult, index) =>
    if soleJobBelowEight c.year c index then
      socialY c.year { adult with wages := 0 }
    else
      let ordinary := socialY c.year adult
      { ordinary with c1 := ordinary.c1 - class1ElectionReduction c.year adult ((elections[index]?).getD false) }
  let c1 := sumInts (current.map (·.c1))
  let c2 := sumInts (current.map (·.c2))
  let n16 := (c.children.filter (·.age < 16)).length
  let caInc := c.gross - c.dividends + (if o.dividendsDeclared then oth.divGross else c.dividends) - ordinaryC1 - sumInts (ss.map (·.c2))
  let basis := allowanceAssessment? c
  let ca := match basis with
    | some (means, employment) => childrenAllowanceAssessedCents c.year n16 means employment
    | none => childrenAllowanceNmw c.year n16 caInc (sumInts (c.adults.map (·.wages)))
  let isMarriedCouple := c.married && c.isCouple
  let tJoint := incomeTax c { o with separate := false }
  let tSep := incomeTax c { o with separate := true }
  let children := (arrField c.raw "children").toList
  let eventGrant := sumInts ((children.filterMap (familyEventGrant? c)).eraseDups.map (·.2.2))
  let couple : List (String × Lean.Json) :=
    if isMarriedCouple then [Out.d "taxJointComputation" tJoint, Out.d "taxSeparateComputation" tSep,
      Out.d "separateSaves" (tJoint - tSep)] else []
  Out.make c "MT" "EUR" (toEuro r.incomeTaxCents) (employeeSocial := c1 + c2) (benefits := ca + eventGrant)
    (detail := [Out.d "taxableIncome" (sumInts r.chargeable),
                Out.d "taxBeforeCredits" (toEuro r.progressiveCents),
                Out.dStr "tables" (String.intercalate "; " (r.tables.map Table.name)),
                Out.d "interestFinalTax" oth.interestWht, Out.d "rentFinalTax" oth.rentFinal,
                Out.d "partTimeTax" (toEuro r.partTimeCents),
                Out.d "dividendGrossDeclared" oth.divGross, Out.d "dividendGrossTaxable" r.divTaxable,
                Out.d "dividendCreditRefundable" (toEuro (r.assessedDivCredit.getD (r.divTaxable * 35))),
                Out.d "prsCreditUsed" (toEuro r.prsUsed),
                Out.d "class1" c1, Out.d "class2" c2, Out.d "childrensAllowance" ca,
                Out.dBool "separateComputation" (isMarriedCouple && o.separate)] ++ couple ++
               (if eventGrant > 0 then [Out.d "birthAdoptionGrant" eventGrant] else []) ++
               (if r.pensionRebateUsed > 0 then [Out.d "pensionRebateUsed" (r.pensionRebateUsed / 100)] else []) ++
               (if r.employmentDeduction > 0 then [Out.d "employmentIncomeDeduction" r.employmentDeduction] else []))
    (unsupported := (if c.year < 2022 then ["years before 2022 are computed with the 2022 (YA 2023) parameters: not modelled"] else []) ++
      (if c.year < 2025 then ["income " ++ toString c.year ++ " = YA " ++ toString (c.year + 1) ++ ": art. 56(1) tables in force before Act IX of 2025; Tenth and Fourteenth Schedules of the year (L.N. 232 of 2023 for 2022, L.N. 257 of 2023 for 2023, L.N. 10 of 2025 for 2024); dividend thresholds, PRS and part-time rules as in the 2024-06-30 text"]
       else (if c.year ≥ 2026 then ["income 2026 = YA 2027: art. 56(1) of Act III of 2026 (nationality conditions of the tables with children taken as met); dividend thresholds retained"] else []) ++
         (if c.adults.zipIdx.any (fun (_, index) => soleJobBelowEight c.year c index) then
            ["Cap.318 art.5, First Schedule Part II item 3: mtSoleJobWeeklyMinutes is actual work for the sole employer in every calendar week. Under eight hours, no compulsory Class One applies, including when a reduced rate is elected. Class Two status on those wages, voluntary payments and prior means are not determined."]
          else if elections.any id then ["Class One assumes ordinary insurable work for the full year; special student rates are not modelled. Class Two and Children's Allowance use earlier schedules."] else ["Class One assumes ordinary insurable work for the full year; no special student rate or part-time election. Class Two and Children's Allowance use earlier schedules."])) ++
      (if (c.year == 2025 || c.year == 2026) && c.adults.any (fun adult => adult.wages > 0 && adult.selfEmployment > 0) then
        ["Cap.318 arts.3,7,10,14: during a full year in ordinary insurable employment, trading profits do not create a concurrent Class Two contribution. An approved substitution, non-overlapping weeks and the claimant's prior-period contributions are not determined. A reduced employee rate requires the actual article 7 election."]
       else if elections.any id then ["Cap.318 art.7(2)(a): the stated employee election covers one otherwise insurable, full-year part-time job with uniform basic pay. Multiple jobs, concurrent self-employment and elections in prior means years are not modelled."] else []) ++ [
      "Children's Allowance supplement, in-work benefit, COLA additional benefit not modelled",
      (if c.year == 2025 || c.year == 2026 then "Ordinary pension exemption is per recipient. Pensioner set-offs exclude separate computations, joint assessments with two eligible pension recipients, and sole-custody special rates. School and childcare fees, rent expenses and donations are not modelled."
       else "deductions (school/childcare fees, rent expenses), donations, pension exemptions not modelled"),
      "capital gains on listed shares not chargeable (art. 5(6)(b))",
      "company tax on dividends (35 %) is not in incomeTax; declared dividends show the refundable credit"] ++
      (if (c.year == 2025 || c.year == 2026) && children.any (fun child =>
         ((child.getObjVal? "mtPublicRegistryEvent").bind Lean.Json.getObj?).toOption.any (fun record => !record.isEmpty)) then
        ["Cap.318 art.85(9): one national grant per reported registered birth or adoption, separate from the recurring allowance. Only same-year event, registration and claim with the identified parent's registered order, qualifying status and continuous ordinary residence immediately before claim are computed. Unresolved claims, cross-year events and international coordination are not determined."] else []) ++
      (if (c.year == 2025 || c.year == 2026) && (o.partTime1 > 0 || o.partTime2 > 0) then
        ["Cap.123 art.90A and S.L.123.39: registered pay assumes qualifying work, hours and payer; other wages and pension stand for registered full-time work and taxable pension. mtPartTimeStudy states full-time instruction or a qualifying apprenticeship. mtPartTimeFamilyPayer identifies the r.3(2) exclusion when relying solely on a spouse. mtPartTimeOrdinaryReturn declares all own part-time income under art.90A(2); liability excludes settlement of earlier withholding. Separate returns, mixed payers and FS4 withholding notices are not determined."] else []) ++
      (if (c.year == 2025 || c.year == 2026) && n16 > 0 then
        [(if basis.isSome then "Basic children's allowance: using the stated household assessment for the whole award year. "
          else "Basic children's allowance is an estimate: current totals stand in for assessed reference-period household means and employment income. ") ++
         "Cap.318 art.76, Second Schedule VII and Fourteenth Schedule VI A note 2. The under-16 maximum is distinct from the supplement; other dated limits and changes of custody or basis during the year are unresolved."] else []) ++
      (if c.year ≥ 2022 && c.year ≤ 2026 && c.adults.any (fun adult => decide (0 < adult.wages)) &&
          (c.dividends != 0 || o.partTime1 > 0 || o.partTime2 > 0 || (c.year < 2025 && c.interest != 0) || (c.isCouple &&
            (c.interest != 0 || c.rentalIncome != 0))) then
        ["Employment-income deduction: mixed final part-time wages, dividends, historical interest and ownership of other assessable household income are not fully resolved."] else []) ++
      (if (c.year == 2025 || c.year == 2026) && isMarriedCouple && o.separate then
        ["Article 50 computations charged to the responsible spouse retain aggregate rounding; separate-return settlement is not modelled."] else []) ++
      (if (c.year == 2025 || c.year == 2026) && c.pensionContributions > 0 then
        ["Retirement contributions are treated as certified qualifying payments; age is the age at payment. A two-adult household total does not identify the contributor and is split equally."] else []) ++
      (if (c.year == 2025 || c.year == 2026) && c.interest > 0 then
        ["Resident household: interest not identified as qualifying in mtInterestSources enters ordinary assessment. Non-resident exemptions, foreign remittance, bearer-account relief and credits on an article 42 determination are not computed."] else []))

def out (c : Canon) : Out := outWith [] c

def country : Country :=
  { code := "MT", name := "Malta", currency := "EUR", year := "2025 (YA 2026)", compute := out, computeWith := outWith }

end MtTax
