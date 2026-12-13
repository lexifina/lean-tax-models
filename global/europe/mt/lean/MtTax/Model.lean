import MtTax.Params
import TaxKernel.Keys
import TaxKernel.KeyRead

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
  applies unless `mtLoneParentConditions` is true. On the 2025 and 2026 keys the ordinary child test is per taxpayer.
* In 2025 and 2026 ordinary interest enters the scale. Only identified art. 41 receipts use art. 33;
  an effective gross-payment election restores ordinary assessment (arts. 34–36). Dividends from listed Maltese
  shares carry 35 % company tax (art. 56(6), 59) and are not declared by default (no further tax); with
  `mtDividendsDeclared` the gross (net / 0.65) is charged and the 35 % credit set off and refunded (art. 31,
  ITMA art. 48; art. 12(1)(c)(iii) exemption does not apply to listed holdings under 0.5 %: its proviso).
  Gains on listed shares: not chargeable (art. 5(6)(b)). Rent: normal rates by default; `mtRentFinal` = 15 % of
  eligible gross receipts, final (art. 31D), with any S.L.123.201 rebate confined to its own lease.
* Part-time work (art. 90A, S.L. 123.39): field `mtPartTime1` / `mtPartTime2` = the part of that adult's wages
  that is registered part-time work; 10 % final up to €10,000, the rest at normal rates; only if the adult has
  other registered full-time employment or taxable pension income, or (2025/26) qualifying instruction or
  apprenticeship, personally or through a cohabiting spouse (art. 90A(9)). Declaring all own part-time
  income on the ordinary return under art. 90A(2) restores the ordinary computation.
* Credits: personal retirement scheme 25 % of contributions, max €750 per person (S.L. 123.163 r. 8),
  The household total `pensionContributions` is split equally unless a dated allocation by certified contributor is supplied.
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
(v)(B) and the related birth/residence conditions are assessed separately from the ordinary parent test. -/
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
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem taxCentsYK_2025 (couple : Bool) (kids : Nat) (t : Table) (x : Int) :
    taxCentsYK 2025 couple kids t x = taxCentsY 2025 t x := by simp [taxCentsYK]
-- continuity of the new tables at their inner limits, and the printed 35 % line of (b)(iv)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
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

/-- L.N. 10 of 2025, Tenth Schedule Part I, as printed for a person born in 1962 or after: category C (10 %) for a wage
that "exceeds €213.55 but does not exceed €523.28", category D (€53.23) for a wage that "exceeds €515.99". The rows
overlap from €516.00 to €523.28 and leave €523.29 to €532.29 to D alone, although 10 % of those wages is less than
€53.23 (MtTax/Findings.lean F5). Two readings (readings.json MT-1):
* `capped` (default): 10 % of the wage up to the category D amount, the rows meeting at €532.29 (Note 2 guarantees
  pensionable income at €27,679.09, i.e. €532.29 a week, of which 10 % is €53.23);
* `printedRows`: the rows as printed: €53.23 above €523.28 (only D applies there); in the overlap C's 10 %.
Resolved for `capped` by the administering department: Department of Social Security, "Social Security
Contributions (Class 1) 2024" (an archived copy 2025-04-15, `mt/law/dss_class1_2024_wb20250415.html`, sha256
b5c3523b…), persons born from 1st January 1962: "C ... €213.54 €532.28 10% 10%", "D ... €532.29 N/A €53.23" (born up
to 31st December 1961: C to €423.07, D from €423.08 €42.31) — the rows meet at €532.29, no overlap, no gap
(readings.json MT-1). -/
inductive Class1Reading where
  | capped
  | printedRows
  deriving Repr, DecidableEq

/-- Category C's printed upper limit, €523.28 a week (cents). -/
def c1RowCTop : Int := 52328

/-- Tenth Schedule Part I, the employee's weekly Class One contribution (cents). Nothing on no wages or at 65+
(pension age; EUROMOD CR MT §2.6.2 "National Insurance is due from 16 to 65"). `r`: see `Class1Reading`. -/
def class1Weekly (age : Nat) (wages : Int) (r : Class1Reading := .capped) : Int :=
  if wages ≤ 0 ∨ age ≥ 65 ∨ age < 16 then 0
  else
    let w := weeklyCents wages
    if w ≤ c1LowWage then (if age < 18 then c1CatA else c1CatB)
    else
      let c := min (divR .halfUp (w * c1RateBp) 10000) (if bornBy1961 age then c1MaxOld else c1MaxNew)
      match r with
      | .capped => c
      | .printedRows => if !bornBy1961 age && c1RowCTop < w then c1MaxNew else c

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
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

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
the last Sunday before the first Monday in January of the following year" (`law/cap318_art2.txt`); Class One and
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
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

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
  -- Cap. 318 arts. 2, 3(1), 5, 7 and 10: ordinary insurable employment occupies the projected weeks.
  let employedAllWeeks := (year == 2025 || year == 2026) && adult.wages > 0
  { projected with c2 := if adult.age < 16 || employedAllWeeks then 0 else projected.c2 }

def class1ElectionReduction (year : Nat) (adult : Adult) (elected : Bool) : Int :=
  let basic := weeklyCents adult.wages
  let schedule := class1Params year
  if elected && year ≥ 2022 && year ≤ 2026 && adult.age ≥ 18 && adult.age < 65 &&
      (adult.selfEmployment == 0 || year == 2025 || year == 2026) && basic ≥ 10 && basic < schedule.lowWage then
    let weeks : Int := contribWeeks year
    toEuro (weeks * schedule.catB) - toEuro (weeks * divR .halfUp basic 10)
  else 0
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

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

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Above the minimum wage nothing changes. -/
theorem caNmw_above (y : Nat) (n : Nat) (inc emp : Int) (h : caNmwFloorApplies y inc emp = false) :
    childrenAllowanceNmw y n inc emp = childrenAllowanceY y n inc := by
  change caNmwFloorCentsApplies y (inc * 100) (emp * 100) = false at h
  simp [childrenAllowanceNmw, childrenAllowanceAssessedCents, h, childrenAllowanceY]
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem nmw_annual_values :
    52 * 18283 = (950716 : Int) ∧ 52 * 19273 = (1002196 : Int) ∧ 52 * 21354 = (1110408 : Int) ∧
    52 * 22178 = (1153256 : Int) ∧ 52 * 22944 = (1193088 : Int) := by decide
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem caWeeksPaid_2025 (inc : Int) : caWeeksPaid 2025 inc = 52 := by
  unfold caWeeksPaid; split <;> simp [show contribWeeks 2025 = 52 by decide]
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem caY_examples :
    caWeeklyPerChildY 2025 0 = caWeeklyPerChild 0 ∧ caWeeklyPerChildY 2025 30000 = caWeeklyPerChild 30000 ∧
    caWeeklyPerChildY 2025 15000 = caWeeklyPerChild 15000 ∧ caWeeklyPerChildY 2022 30000 = 865 := by decide

/-! ## Income tax -/

/-- A child that makes a parent: "not over 18 years of age" (education to 23 not in the household contract). -/
def qualifyingChildren (c : HouseholdLine) : Nat := (c.children.filter (·.age ≤ 18)).length

structure FamilyScope where
  ordinary : Bool := false
  enhanced : Nat := 0
  custody : Bool := false

def FamilyScope.table (scope : FamilyScope) : Table :=
  if scope.ordinary || scope.enhanced > 0 then .parent else .single

def familyScope (c : HouseholdLine) (individual : Option Nat) : FamilyScope := Id.run do
  if c.year < 2022 || c.year > 2026 then
    let count := qualifyingChildren c
    return ⟨count > 0, count, count > 0⟩
  let adults := TaxKernel.K.«adults».arr c.raw
  let relevant := if c.married && c.isCouple then adults.toList else
    ((adults[individual.getD 0]?).toList)
  let statuses := (relevant.filterMap (fun person => ((person.getObjVal? TaxKernel.K.«mtArt56Status».name).bind Lean.Json.getStr?).toOption)).filter (· != "")
  let parent := (adults[individual.getD 0]?).getD .null
  let european := statuses.isEmpty || statuses.contains "euEeaNational"
  let longTerm := statuses.contains "nonEuEeaLongTermResident"
  let children := TaxKernel.K.«children».arr c.raw
  return c.children.zipIdx.foldl (fun (scope : FamilyScope) (child, index) =>
    let facts := (children[index]?).getD .null
    let ofAge := child.age ≤ 18 || (child.age ≤ 23 && TaxKernel.K.«mtFullTimeEducation».bool facts)
    let roles := TaxKernel.K.«mtParentBasis».arr facts
    let role := ((roles[individual.getD 0]?).bind (fun entry => entry.getStr?.toOption)).getD ""
    let specialCustody := fun value => value == "ownChildCustody" || (c.isCouple &&
      ((c.married && value == "spouseChildCustody") || (!c.married && value == "certifiedCohabitantChildCustody")))
    let custody := fun value => ["ownChildCustody", "spouseChildCustody", "certifiedCohabitantChildCustody", "otherChildCustody"].contains value
    let held := roles.isEmpty || (match individual with
      | none => (roles.toList.take c.adults.length).any (fun entry => custody (entry.getStr?.toOption.getD ""))
      | some _ => custody role)
    let maintenance := individual.isSome && role == "ownChildMaintenance12t"
    let basic := roles.isEmpty || role == "ownChildCustody" || maintenance || (held && TaxKernel.K.«mtIsParent».bool parent)
    let special := roles.isEmpty || (if individual.isNone then held else specialCustody role || maintenance)
    let enhanced := c.year == 2026 && ofAge && special &&
      (european || (longTerm && TaxKernel.K.«mtBornInMalta».bool facts && TaxKernel.K.«mtResidentInMalta».bool facts))
    let soleAge := ofAge || (child.age ≤ 23 && TaxKernel.K.«mtQualifyingApprenticeship».bool facts) || TaxKernel.K.«mtIncapacityForSelfMaintenance».bool facts
    let incomeOk := match facts.getObjVal? TaxKernel.K.«mtOwnIncomeCents».name with
      | .error _ => true
      | .ok value => value.getNat?.toOption.any (· ≤ 340000)
    -- Cap. 123 art. 56(1)(b), second proviso (income 2022–24): “if gainfully occupied did not earn income in excess of €3,400”.
    let ordinaryIncomeOk := c.year ≥ 2025 || !TaxKernel.K.«mtGainfullyOccupied».bool facts ||
      ((facts.getObjVal? TaxKernel.K.«mtOwnIncomeCents».name).bind Lean.Json.getNat?).toOption.any (· ≤ 340000)
    let soleCustody := if c.year < 2025 then decide (child.age ≤ 18) else soleAge && held && incomeOk
    { ordinary := scope.ordinary || (ofAge && basic && ordinaryIncomeOk), enhanced := scope.enhanced + (if enhanced then 1 else 0),
      custody := scope.custody || soleCustody }) {}

def statedFamilyScope (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026) && ((TaxKernel.K.«adults».arr c.raw).any (fun adult =>
    ((adult.getObjVal? TaxKernel.K.«mtArt56Status».name).bind Lean.Json.getStr?).toOption.any (· != "") || TaxKernel.K.«mtIsParent».bool adult) ||
    (TaxKernel.K.«children».arr c.raw).any (fun child => !(TaxKernel.K.«mtParentBasis».arr child).isEmpty ||
       TaxKernel.K.«mtFullTimeEducation».bool child || TaxKernel.K.«mtBornInMalta».bool child || TaxKernel.K.«mtResidentInMalta».bool child ||
       TaxKernel.K.«mtQualifyingApprenticeship».bool child || TaxKernel.K.«mtIncapacityForSelfMaintenance».bool child || TaxKernel.K.«mtOwnIncomeCents».int child > 0))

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

def options (c : HouseholdLine) : Options :=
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
  let source := (receipt.getObjVal? TaxKernel.K.«source».name >>= Lean.Json.getStr?).toOption.getD ""
  let domestic := ["maltaLicensedBankNonBearerDeposit", "maltaGovernmentOrAgency",
    "maltaStatutoryBody", "domesticPublicIssue"].contains source
  let foreignInstrument := source == "foreignPublicIssue" ||
    (source == "foreignLicensedBankDeposit" && TaxKernel.K.«viaAuthorisedIntermediary».bool receipt)
  let foreignEligible := foreignInstrument &&
    (TaxKernel.K.«article9BQualifyingAsset».bool receipt || TaxKernel.K.«article9BIncomeAndTransfersDeclared».bool receipt)
  (domestic || foreignEligible) && !TaxKernel.K.«grossElectionEffective».bool receipt &&
    !TaxKernel.K.«article42Determination».bool receipt

def finalInterestBase (c : HouseholdLine) : Int :=
  let receipts := (TaxKernel.K.«mtInterestSources».arr c.raw).toList
  let amount := fun receipt => TaxKernel.K.«amount».int receipt
  if receipts.any (fun receipt => amount receipt < 0) || sumInts (receipts.map amount) > c.interest then 0
  else sumInts ((receipts.filter finalInterestSource).map amount)

structure RentalCharge where
  ordinary : Int := 0
  finalCents : Int := 0
  rebateCents : Int := 0

def finalTenement (lease : Lean.Json) : Bool :=
  let kind := ((lease.getObjVal? TaxKernel.K.«kind».name).bind Lean.Json.getStr?).toOption.getD ""
  if ["residentialDwelling", "registeredLongPrivateDwelling", "nonCommercialGarage"].contains kind then true
  else if kind == "commercialTenement" || kind == "club" then
    let tenant := ((lease.getObjVal? TaxKernel.K.«tenant».name).bind Lean.Json.getStr?).toOption.getD ""
    let within := fun key => ((lease.getObjVal? key).bind Lean.Json.getNat?).toOption.any (· ≤ 2500)
    tenant == "individual" || (tenant == "body" && within "lessorOwnershipBp" && within "lessorControlBp")
  else false

def leaseRebateCentDays (year : Nat) (lease : Lean.Json) : Int :=
  let kind := ((lease.getObjVal? TaxKernel.K.«kind».name).bind Lean.Json.getStr?).toOption.getD ""
  let months := TaxKernel.K.«originalTermMonths».int lease
  let bedrooms := TaxKernel.K.«contractBedrooms».int lease
  let days := TaxKernel.K.«daysInForce».int lease
  let yearDays : Int := daysIn year
  if kind != "registeredLongPrivateDwelling" || !TaxKernel.K.«claimFiledWithPayment».bool lease ||
      months < 24 || bedrooms < 1 || days < 1 || days > yearDays then 0
  else
    let tier := (if months < 36 then 100 else 200) + 100 * min 3 bedrooms
    min (TaxKernel.K.«grossRent».int lease * 15 * yearDays) (tier * 100 * days)

def rentalCharge (c : HouseholdLine) (o : Options) : RentalCharge := Id.run do
  if !o.rentFinal then return { ordinary := c.rentalIncome }
  if c.year != 2025 && c.year != 2026 then return { finalCents := c.rentalIncome * rentFinalBp / 100 }
  let gross := pos c.rentalIncome
  let .ok itemized := c.raw.getObjVal? TaxKernel.K.«mtRentalLeases».name | return { finalCents := gross * 15 }
  let .ok entries := itemized.getArr? | return { ordinary := gross }
  let leases := entries.toList
  let ordinals := leases.map fun lease => ((lease.getObjVal? TaxKernel.K.«leaseNumber».name).bind Lean.Json.getNat?).toOption.getD 0
  if ordinals.contains 0 || ordinals.eraseDups.length != ordinals.length ||
      leases.any (fun lease => !((lease.getObjVal? TaxKernel.K.«grossRent».name).bind Lean.Json.getNat?).isOk) ||
      sumInts (leases.map (fun lease => TaxKernel.K.«grossRent».int lease)) != gross then return { ordinary := gross }
  let eligible := leases.filter finalTenement
  let finalGross := sumInts (eligible.map (fun lease => TaxKernel.K.«grossRent».int lease))
  let rebate := divR .halfUp (sumInts (eligible.map (leaseRebateCentDays c.year))) (daysIn c.year)
  return { ordinary := gross - finalGross, finalCents := finalGross * 15 - rebate, rebateCents := rebate }

def other (c : HouseholdLine) (o : Options) : Other :=
  let inScope := c.year == 2025 || c.year == 2026
  let finalBase := if o.interestDeclared then 0 else if inScope then finalInterestBase c else c.interest
  let iDecl := (if inScope then pos c.interest else c.interest) - finalBase
  let iWht := finalBase * interestWhtBp / 100
  let rent := rentalCharge c o
  let rDecl := rent.ordinary
  let rFin := rent.finalCents
  -- gross dividend = net / (1 − 35 %), to the euro; credit = gross − net (art. 31: dividend "to include tax")
  let dGross := if o.dividendsDeclared then divR .halfUp (c.dividends * 10000) (10000 - companyRateBp) else 0
  let dCred := dGross * 35  -- cents: 35 % of the gross (before the art. 12(1)(c)(iii) split)
  -- Income Tax Act (Cap. 123, consolidation up to Act III of 2026):
  -- art. 4(1)(c): foreign dividends outside the Maltese taxed-account full-imputation exclusion of art. 68(1)
  -- enter chargeable income at progressive rates (art. 56(1)) without the 35 % domestic imputation credit;
  -- art. 4(1) & art. 5(1)(a): taxable capital gains (non-exempt securities, business, IP, or immovable property
  -- outside art. 5A) enter chargeable income at progressive rates;
  -- art. 5A(5)(a): standard final property transfer tax is 8 % of transfer value (800 bp).
  let foreignDiv := if inScope then pos (TaxKernel.K.«mtForeignDividends».int c.raw) else 0
  let taxableCg := if inScope then pos (TaxKernel.K.«mtTaxableCapitalGains».int c.raw) else 0
  let propTransferFin := if inScope then pos (TaxKernel.K.«mtPropertyTransferValue».int c.raw) * 8 else 0
  { declared := iDecl + rDecl + foreignDiv + taxableCg, divCredit := dCred, flatCents := iWht + rFin + propTransferFin,
    interestWht := toEuro iWht, rentFinal := toEuro rFin, divGross := dGross }

/-- Part-time 10 % (art. 90A): the qualifying part of `pt` (capped at €10,000) and the tax on it (cents). -/
def partTime (pt wages pension : Int) (spouseQualifies : Bool) : Int × Int :=
  let pt := clamp 0 wages pt
  let own : Bool := decide (wages - pt > 0) || decide (pension > 0)
  if pt > 0 ∧ (own || spouseQualifies) = true then
    let q := min pt partTimeLimitEmployment
    (q, q * partTimeBp / 100)
  else (0, 0)

def partTimeFacts (c : HouseholdLine) (index : Nat) : Lean.Json :=
  if c.year == 2025 || c.year == 2026 then ((TaxKernel.K.«adults».arr c.raw)[index]?).getD .null else .null

def partTimeEducation (facts : Lean.Json) : Bool :=
  let status := ((facts.getObjVal? TaxKernel.K.«mtPartTimeStudy».name).bind Lean.Json.getStr?).toOption
  status == some "fullTimeInstruction" || status == some "qualifyingApprenticeship"

def reportedPartTime (pt : Int) (adult : Adult) (facts : Lean.Json) (spouseQualifies : Bool) : Int × Int :=
  if TaxKernel.K.«mtPartTimeOrdinaryReturn».bool facts then (0, 0)
  else partTime pt adult.wages adult.pension (partTimeEducation facts ||
    (spouseQualifies && !TaxKernel.K.«mtPartTimeFamilyPayer».bool facts))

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
  custodyParentRate : Bool := false
  pensionRebateUsed : Int := 0
  employmentDeduction : Int := 0
  educationFees : Int := 0
  deriving Repr

def pensionInBase (year : Nat) (a : Adult) : Int :=
  if a.age < 61 ∨ a.pension ≤ 0 then a.pension
  else if year = 2025 then max (a.pension / 5) (a.pension - 13309)
  else if year = 2026 then max 0 (a.pension - 37104)
  else a.pension

def personalPensionSetOff (table : Table) (pension : Int) : Int :=
  match table with
  | .single => min 69600 (pos (pension - 12000) * 15)
  | .parent => min 54600 (pos (pension - 13000) * 15)
  | .married => 0

/-- One adult's earnings that enter the progressive tables, after removing qualifying part-time income. -/
def earn (year : Nat) (a : Adult) (ptq : Int) : Int :=
  a.wages - ptq + a.selfEmployment + pensionInBase year a

/-- S.L. 123.149 rr.2–3. Limits on income from employment per annum: L.N.28/2022 “€10,020”,
4/2023 “€10,535”, 1/2024 “€11,620”, 358/2024 “€12,050”, 279/2025 “€12,445” (income 2022–26).
R.3: “amount determined by deducting” €9,100 (ordinary single, through 2024), €10,500 (ordinary
parent, 2023 and 2024), or €12,000 (ordinary single, 2025–26) from the employment income. -/
def employmentDeduction (c : HouseholdLine) (o : Options) (index : Nat) (adult : Adult) (table : Table)
    (partTimeFinal : Int) : Int :=
  let ceiling : Int := match c.year with
    | 2022 => 10020 | 2023 => 10535 | 2024 => 11620 | 2025 => 12050 | 2026 => 12445 | _ => 0
  let base : Int := match table with
    | .single => if c.year < 2025 then 9100 else 12000
    | .parent => if c.year == 2023 || c.year == 2024 then 10500 else ceiling
    | .married => ceiling
  let fees := intField (((TaxKernel.K.«adults».arr c.raw)[index]?).getD .null) "mtDirectorFees"
  let ordinaryInterest := c.interest != 0 && (o.interestDeclared || c.year < 2025 || c.interest != finalInterestBase c)
  if adult.wages > ceiling || adult.wages ≤ base || fees != 0 || partTimeFinal != 0 ||
     adult.selfEmployment != 0 || pensionInBase c.year adult != 0 || ordinaryInterest ||
     (rentalCharge c o).ordinary != 0 || c.dividends != 0 then 0
  else adult.wages - base

def directorFeesForAllocation (c : HouseholdLine) (index : Nat) (adult : Adult) (registered : Int) : Int :=
  if c.year != 2025 && c.year != 2026 then 0 else
    let person := ((TaxKernel.K.«adults».arr c.raw)[index]?).getD .null
    let fees := ((person.getObjVal? TaxKernel.K.«mtDirectorFees».name).bind Lean.Json.getNat?).toOption.getD 0
    if (fees : Int) ≤ adult.wages - clamp 0 adult.wages registered then fees else 0

def responsibleSpouse (c : HouseholdLine) : Nat :=
  ((c.raw.getObjVal? TaxKernel.K.«mtResponsibleSpouse».name).bind Lean.Json.getNat?).toOption.getD 0

def couplePartTime (c : HouseholdLine) (o : Options) (first second : Adult) : (Int × Int) × (Int × Int) :=
  let facts1 := partTimeFacts c 0
  let facts2 := partTimeFacts c 1
  let qualifies := fun (adult : Adult) registered facts =>
    adult.wages - clamp 0 adult.wages registered > 0 || adult.pension > 0 || partTimeEducation facts
  (reportedPartTime o.partTime1 first facts1 (c.married && qualifies second o.partTime2 facts2),
   reportedPartTime o.partTime2 second facts2 (c.married && qualifies first o.partTime1 facts1))

def applicableComputation (c : HouseholdLine) (o : Options) : Options :=
  if !o.separate || !c.married || (c.year != 2025 && c.year != 2026) then o else
    match c.adults with
    | [first, second] =>
      let ((final1, _), (final2, _)) := couplePartTime c o first second
      let possible := fun (index : Nat) (adult : Adult) (registered finalPay : Int) =>
        adult.wages - finalPay > directorFeesForAllocation c index adult registered ||
        adult.selfEmployment != 0 || pensionInBase c.year adult > 0
      let firstEarns := possible 0 first o.partTime1 final1
      let secondEarns := possible 1 second o.partTime2 final2
      let eligible := match responsibleSpouse c with
        | 1 => secondEarns
        | 2 => firstEarns
        | _ => firstEarns || secondEarns
      { o with separate := eligible }
    | _ => o

def feeNat? (record : Lean.Json) (field : String) : Option Nat :=
  ((record.getObjVal? field).bind Lean.Json.getNat?).toOption

def namedFeeSchool (record : Lean.Json) : Bool :=
  let school := ((record.getObjVal? TaxKernel.K.«namedSchool».name).bind Lean.Json.getStr?).toOption.getD ""
  ["Accelarated Christian Academy", "Anthony Lawrence Bartolo School", "Chiswick House", "Garendon",
   "Little Angels", "Mariam Al Batool School", "Newark Junior School", "San Andrea School",
   "San Anton School", "St. Edwards College", "St. Joseph School", "St. Catherine’s High School",
   "St. Martin’s College", "St. Michael’s Foundation", "Thi Lakin", "Verdala International"].contains school

def schoolFees? (year payer : Nat) (child : Lean.Json) : Option Nat := do
  let claim ← (child.getObjVal? TaxKernel.K.«mtSchoolFeeClaim».name).toOption
  guard (feeNat? claim "incomeYear" == some year && feeNat? claim "claimant" == some payer &&
    TaxKernel.K.«ministryConfirmed».bool claim && TaxKernel.K.«schoolReturnConfirmed».bool claim)
  let level ← ((claim.getObjVal? TaxKernel.K.«level».name).bind Lean.Json.getStr?).toOption
  let ceiling ← match level with
    | "registeredPrivateKindergarten" => some 350000
    | "licensedIndependentPrimary" => some 460000
    | "licensedIndependentSecondary" => some 650000
    | _ => none
  let own ← feeNat? claim "certifiedPaidCents"
  guard (own > 0)
  let other ← if (claim.getObjVal? TaxKernel.K.«otherSeparatedParentPaidCents».name).isOk then feeNat? claim "otherSeparatedParentPaidCents" else some 0
  let total := own + other
  let apportioned := (min ceiling total * own + 100 * total - 1) / (100 * total)
  let personal := (min ceiling own + 99) / 100
  let listed := namedFeeSchool claim
  let outside := TaxKernel.K.«schoolOutsideNamedList».bool claim
  let school ← if apportioned == personal then some personal
    else if listed && !outside then some apportioned else if outside && !listed then some personal else none
  let facilitator := if other == 0 && listed && !outside && TaxKernel.K.«specialNeedsBoardAdvised».bool claim then
    (min 932000 ((feeNat? claim "facilitatorPaidToSchoolCents").getD 0) + 99) / 100 else 0
  return school + facilitator

def childcareFees? (year payer : Nat) (child : Lean.Json) : Option Nat := do
  let claim ← (child.getObjVal? TaxKernel.K.«mtChildcareFeeClaim».name).toOption
  guard (feeNat? claim "incomeYear" == some year && feeNat? claim "claimant" == some payer &&
    TaxKernel.K.«centreApproved».bool claim && TaxKernel.K.«centreReturnConfirmed».bool claim)
  let endAge ← feeNat? child "age"
  let age ← if (claim.getObjVal? TaxKernel.K.«ageDuringCare».name).isOk then feeNat? claim "ageDuringCare" else some endAge
  guard (age < 12 && age ≤ endAge && endAge ≤ age + 1)
  let billed ← feeNat? claim "grossFeeCents"
  let subsidy ← feeNat? claim "subsidiesAndRebatesCents"
  let paid ← feeNat? claim "netReceiptedCents"
  guard (paid > 0 && paid ≤ billed - subsidy)
  return (min 200000 paid + 99) / 100

def educationFees (c : HouseholdLine) (payer : Nat) : Int :=
  if c.year != 2025 && c.year != 2026 then 0 else
    Int.ofNat ((TaxKernel.K.«children».arr c.raw).foldl (fun total child => total +
      (schoolFees? c.year payer child).getD 0 + (childcareFees? c.year payer child).getD 0) 0)

def feeAdjustedBase (amount fees : Int) : Int := if fees == 0 then amount else pos (amount - fees)

def firstRetirementPayment? (c : HouseholdLine) : Option Int := do
  guard ((c.year == 2025 || c.year == 2026) && c.adults.length == 2 && c.pensionContributions > 0)
  let record ← (c.raw.getObjVal? TaxKernel.K.«mtRetirementPayerAllocation».name).toOption
  guard (feeNat? record "contributionYear" == some c.year)
  let paid ← feeNat? record "firstAdultEuros"
  guard ((paid : Int) ≤ c.pensionContributions)
  return Int.ofNat paid

-- Cap. 123 art. 56 as amended by Act VII of 2022 s.28: employment/self-employment tax rebate (YA 2023-2026, income 2022-2025).
-- Joint computation (married): ONE rebate on total household employment income, married table thresholds.
-- Separate computation: rebate per person on own employment income, own table thresholds.
-- Single/parent adult: rebate on own employment income, own table thresholds.
-- Married: 0-20000→€140, 20001-40000→€110, 40001-59999→€65; ≥60000→0.
-- Single:  0-15000→€125, 15001-30000→€95,  30001-59999→€60; ≥60000→0.
-- Parent:  0-15000→€135, 15001-30000→€105, 30001-59999→€60; ≥60000→0.
def empRebateCents (year : Nat) (t : Table) (earnIncome : Int) : Int :=
  if year < 2022 || year > 2024 then 0  -- Act VII of 2022 s.28: rebate for income 2022-2024; from 2025 revised tables supersede
  else if earnIncome <= 0 || earnIncome >= 60000 then 0
  else match t with
    | .married => if earnIncome <= 20000 then 14000 else if earnIncome <= 40000 then 11000 else 6500
    | .single  => if earnIncome <= 15000 then 12500 else if earnIncome <= 30000 then 9500  else 6000
    | .parent  => if earnIncome <= 15000 then 13500 else if earnIncome <= 30000 then 10500 else 6000

def beforePensionRebate (c : HouseholdLine) (o : Options) : Result :=
  let oth := other c o
  let settle := !(c.isCouple && c.married && o.separate)  -- assessmentCents applies for all years (Cap.123 art.56(1)(a))
  let assessed := fun cents => if settle then assessmentCents cents else cents
  -- S.L. 123.163 rr.4,8: “eighteen years of age or over” at payment; “twenty-five percent (25%)” of
  -- qualifying contributions, “may not exceed seven hundred and fifty euro (€750)” per individual.
  let credit := fun (adult : Adult) amount =>
    if (c.year == 2025 || c.year == 2026) && adult.age < 18 then 0
    else if c.year == 2025 || c.year == 2026 then assessmentCents (min (prsCap * 100) (pos amount * prsRateBp / 100))
    else prsCredit amount * 100
  match c.adults with
  | [a, b] =>
    let ((q1, t1), (q2, t2)) := couplePartTime c o a b
    let e1 := earn c.year a q1
    let e2 := earn c.year b q2
    let firstPayment := (firstRetirementPayment? c).getD (half1 c.pensionContributions)
    let pc1 := credit a firstPayment
    let pc2 := credit b (c.pensionContributions - firstPayment)
    let ptc := t1 + t2
    let education1 := educationFees c 1
    let education2 := educationFees c 2
    if c.married && !o.separate then
      let ciX := e1 + e2 + oth.declared
      let dt := divTaxable o.unlisted .married (ciX - education1 - education2) oth.divGross
      let ci := feeAdjustedBase (ciX + dt) (education1 + education2)
      let tx := assessed (taxCentsYK c.year true (familyScope c none).enhanced .married ci)
      let dc := assessed (dt * 35)
      { incomeTaxCents := afterCredits tx (pc1 + pc2) dc + oth.flatCents + ptc,
        progressiveCents := tx, partTimeCents := ptc, chargeable := [ci], tables := [.married],
        prsUsed := min (pos tx) (pc1 + pc2), divTaxable := dt, assessedDivCredit := some dc,
        educationFees := education1 + education2 }
    else
      -- separate computation (art. 50) or two unmarried adults: each on 56(1)(b); other income with the higher
      -- earner (art. 50(1) proviso; for unmarried adults the contract's investment split would be equal, but the
      -- household totals are attributed the same way so that the two cases compare like with like)
      let family1 := familyScope c (some 0)
      let family2 := familyScope c (some 1)
      let fees1 := if c.married then directorFeesForAllocation c 0 a o.partTime1 else 0
      let fees2 := if c.married then directorFeesForAllocation c 1 b o.partTime2 else 0
      let eligible1 := e1 - fees1
      let eligible2 := e2 - fees2
      let first := eligible1 > eligible2 || (eligible1 == eligible2 &&
        !(c.married && (c.year == 2025 || c.year == 2026) && responsibleSpouse c == 2))
      let shared := fees1 + fees2 + oth.declared
      let (cx1, cx2) := if first then (eligible1 + shared, eligible2) else (eligible1, eligible2 + shared)
      let dt := divTaxable o.unlisted (if first then family1.table else family2.table)
        (if first then cx1 - education1 else cx2 - education2) oth.divGross
      let relief1 := employmentDeduction c o 0 a family1.table q1
      let relief2 := employmentDeduction c o 1 b family2.table q2
      let ci1 := feeAdjustedBase (cx1 - relief1 + (if first then dt else 0)) education1
      let ci2 := feeAdjustedBase (cx2 - relief2 + (if first then 0 else dt)) education2
      let x1 := assessed (taxCentsYK c.year true family1.enhanced family1.table ci1)
      let x2 := assessed (taxCentsYK c.year true family2.enhanced family2.table ci2)
      let dc := assessed (dt * 35)
      let (d1, d2) := if first then (dc, 0) else (0, dc)
      let ownRebate := fun (adult : Adult) (scope : FamilyScope) (tax pensionCredit : Int) =>
        if c.year == 2025 && !c.married && adult.age ≥ 61 && !(o.loneParent && scope.custody) then
          min (pos (tax - pensionCredit)) (assessmentCents (personalPensionSetOff scope.table (pensionInBase c.year adult)))
        else 0
      let rebate1 := ownRebate a family1 x1 pc1
      let rebate2 := ownRebate b family2 x2 pc2
      let r1 := afterCredits x1 (pc1 + rebate1) d1
      let r2 := afterCredits x2 (pc2 + rebate2) d2
      let settleCombined := (c.year == 2025 || c.year == 2026) && c.married && o.separate &&
        a.pension == 0 && b.pension == 0 && pc1 ≤ x1 && pc2 ≤ x2
      let progressive := if settleCombined then assessmentCents (x1 + x2) else x1 + x2
      let dividendCredit := if settleCombined then assessmentCents dc else dc
      { incomeTaxCents := (if settleCombined then progressive - pc1 - pc2 - dividendCredit else r1 + r2) + oth.flatCents + ptc,
        progressiveCents := progressive, partTimeCents := ptc,
        chargeable := [ci1, ci2], tables := [family1.table, family2.table],
        prsUsed := min (pos x1) pc1 + min (pos x2) pc2, divTaxable := dt, assessedDivCredit := some dividendCredit,
        pensionRebateUsed := rebate1 + rebate2,
        employmentDeduction := relief1 + relief2, educationFees := education1 + education2 }
  | a :: _ =>
    let (q1, t1) := reportedPartTime o.partTime1 a (partTimeFacts c 0) false
    let family := familyScope c (some 0)
    let tb : Table := if o.loneParent && family.custody then .married else family.table
    let relief := employmentDeduction c o 0 a tb q1
    let ciX := earn c.year a q1 + oth.declared - relief
    let education := educationFees c 1
    let fullIncome := feeAdjustedBase (ciX + oth.divGross) education
    let custodyParentRate := c.year == 2026 && tb == .married && family.enhanced ≥ 2 &&
      taxCentsYK c.year false family.enhanced .parent fullIncome < taxCents .married fullIncome
    let applied := if custodyParentRate then .parent else tb
    let dt := divTaxable o.unlisted applied (ciX - education) oth.divGross
    let ci := feeAdjustedBase (ciX + dt) education
    let tx := assessed (taxCentsYK c.year false family.enhanced applied ci)
    let dc := assessed (dt * 35)
    let pc := credit a c.pensionContributions
    { incomeTaxCents := afterCredits tx pc dc + oth.flatCents + t1, progressiveCents := tx,
      partTimeCents := t1, chargeable := [ci], tables := [applied], custodyParentRate := custodyParentRate,
      prsUsed := min (pos tx) pc, divTaxable := dt,
      assessedDivCredit := some dc, employmentDeduction := relief, educationFees := education }
  | [] => { incomeTaxCents := 0, progressiveCents := 0, partTimeCents := 0, chargeable := [], tables := [],
            prsUsed := 0 }

def compute (c : HouseholdLine) (o : Options) : Result :=
  let o := applicableComputation c o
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
        | .single | .parent => (personalPensionSetOff table pension, 0)
        | .married =>
          if joint then
            let first := ratePart pension 15000 24600
            (first, min 54000 (pos ((chargeable - 15000) * 15 - first)))
          else (0, 0)
      else if c.year == 2026 && joint && table == .married && (familyScope c none).enhanced == 0 then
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
def incomeTax (c : HouseholdLine) (o : Options) : Int := toEuro (compute c o).incomeTaxCents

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
def euromodOptions (c : HouseholdLine) : Options :=
  let o := { options c with loneParent := false }
  if c.married && c.isCouple then
    { o with separate := decide (incomeTax c { o with separate := true } < incomeTax c { o with separate := false }) }
  else o

-- Cap. 318 arts. 5, 7(1), First Schedule Part II item 3: insurability is determined by calendar week.
def classOneWeeklyEvidenceYear (year : Nat) : Bool := 2022 ≤ year && year ≤ 2026

def soleJobBelowEight (year : Nat) (household : HouseholdLine) (index : Nat) : Bool :=
  let person := ((TaxKernel.K.«adults».arr household.raw)[index]?).getD .null
  match (person.getObjVal? TaxKernel.K.«mtSoleJobWeeklyMinutes».name).bind Lean.Json.getNat? with
  | .ok minutes => classOneWeeklyEvidenceYear year && TaxKernel.K.«wages».int person > 0 && 0 < minutes && minutes < 480
  | .error _ => false

def allowanceAssessment? (household : HouseholdLine) : Option (Int × Int) := do
  -- Cap. 318 art. 76(2): use the household's assessed yearly means for the award year.
  guard (2022 ≤ household.year && household.year ≤ 2026)
  let assessment ← (household.raw.getObjVal? TaxKernel.K.«mtChildAllowanceAssessment».name).toOption
  let amount := fun name => ((assessment.getObjVal? name).bind Lean.Json.getNat?).toOption
  let year ← amount "awardYear"
  guard (year == household.year)
  let means ← amount "reckonableIncomeCents"
  let employment ← amount "employmentIncomeCents"
  return (Int.ofNat means, Int.ofNat employment)

def article76ExcludedWeeks (year : Nat) (child : Lean.Json) : Nat := Id.run do
  unless year == 2025 || year == 2026 do return 0
  let some age := feeNat? child "age" | return 0
  let some award := (child.getObjVal? TaxKernel.K.«mtChildAllowanceExclusion».name).toOption | return 0
  let some weeks := feeNat? award "finalisedWeeks" | return 0
  let basis := ((award.getObjVal? TaxKernel.K.«basis».name).bind Lean.Json.getStr?).toOption
  unless age < 16 && feeNat? award "awardYear" == some year && weeks ≤ (contribWeeks year).toNat &&
    (basis == some "article76ACareAwardDue" || (age ≥ 14 && basis == some "article27VisualAssistancePayable")) do return 0
  return weeks

def familyEventGrant? (household : HouseholdLine) (child : Lean.Json) : Option (Nat × Nat × Int) := do
  let year := household.year
  guard (year == 2025 || year == 2026)
  let event ← (child.getObjVal? TaxKernel.K.«mtPublicRegistryEvent».name).toOption
  let number := fun (record : Lean.Json) name => ((record.getObjVal? name).bind Lean.Json.getNat?).toOption
  let text := fun (record : Lean.Json) name => ((record.getObjVal? name).bind Lean.Json.getStr?).toOption
  let kind ← text event "kind"
  guard (kind == "adoption" || (kind == "birth" && number child "age" == some 0))
  guard (number event "eventYear" == some year && number event "registrationYear" == some year &&
    number event "claimYear" == some year)
  let claimant ← number event "claimantParent"
  let order ← number event "registeredOrderForParent"
  guard (claimant > 0 && order > 0)
  let parent ← (TaxKernel.K.«adults».arr household.raw)[claimant - 1]?
  let residence ← number parent "mtContinuousResidenceYearsBeforeClaim"
  let status ← text parent "mtClaimantStatus"
  guard (residence ≥ 10 && (status == "malteseCitizen" || status == "euCitizen" || status == "spouseOfMalteseCitizen"))
  let amount : Int := (if year == 2025 then 500 else 1000) + (if order == 1 then 0 else if order == 2 then 500 else 1000)
  return (claimant, order, amount)

def annualCoursePayment (household : HouseholdLine) (child : Lean.Json) : Int := Id.run do
  unless household.year == 2025 || household.year == 2026 do return 0
  let some attendance := (child.getObjVal? TaxKernel.K.«mtPostSecondaryAttendance».name).toOption | return 0
  let number := fun (record : Lean.Json) (field : String) => ((record.getObjVal? field).bind Lean.Json.getNat?).toOption
  let some age := number child "age" | return 0
  let some parent := number attendance "residentParent" | return 0
  let some stage := number attendance "courseYear" | return 0
  let regular := match attendance.getObjVal? TaxKernel.K.«nonstandardProgression».name with
    | .error _ => true
    | .ok value => value == .bool false
  if number attendance "awardYear" == some household.year && 16 ≤ age && age < 21 &&
      0 < parent && parent ≤ household.adults.length && 1 ≤ stage && stage ≤ 3 &&
      TaxKernel.K.«fullTime».bool attendance && TaxKernel.K.«mfheaRecognised».bool attendance &&
      regular then return 500
  return 0

def soleJobPayroll? (year : Nat) (household : HouseholdLine) (adult : Adult) (index : Nat) : Option (Int × Int) := do
  guard (classOneWeeklyEvidenceYear year && adult.wages > 0 && adult.selfEmployment == 0 && adult.pension == 0)
  let person ← (TaxKernel.K.«adults».arr household.raw)[index]?
  guard (TaxKernel.K.«mtDirectorFees».int person == 0)
  let periods ← ((person.getObjVal? TaxKernel.K.«mtSoleJobPayPeriods».name).bind Lean.Json.getArr?).toOption
  guard (!periods.isEmpty)
  let scalar := ((person.getObjVal? TaxKernel.K.«mtSoleJobWeeklyMinutes».name).bind Lean.Json.getNat?).toOption
  let elected := TaxKernel.K.«mtInsurablePartTimeElection».bool person
  let schedule := class1Params year
  let mut lastWeek : Nat := 0
  let mut lastAge : Nat := 0
  let mut gross : Int := 0
  let mut employee : Int := 0
  let mut employer : Int := 0
  for period in periods do
    let number := fun key => ((period.getObjVal? key).bind Lean.Json.getNat?).toOption
    let count ← number "weeks"
    let first ← number "firstWeek"
    let minutes ← number "weeklyMinutes"
    let pay ← number "weeklyBasicCents"
    let age ← number "ageDuringWeeks"
    guard (count > 0 && first > lastWeek && minutes > 0 && minutes ≤ 10080 && pay > 0 && (year < 2025 || pay ≥ 10) &&
      age ≥ lastAge && age ≤ adult.age && adult.age ≤ age + 1 && (scalar.getD 0 == 0 || scalar == some minutes))
    lastWeek := first + count - 1
    lastAge := age
    let basic : Int := pay
    gross := gross + count * basic
    if age ≥ 16 && age < 65 && minutes ≥ 480 then
      let capped := min (divR .halfUp basic 10) (if adult.age + 1961 ≥ year then schedule.maxOld else schedule.maxNew)
      let charge := if basic ≤ schedule.lowWage then (if age < 18 then schedule.catA else schedule.catB) else capped
      let reduced := elected && TaxKernel.K.«partTimeContract».bool period && age ≥ 18 && basic < schedule.lowWage
      employee := employee + count * (if reduced then divR .halfUp basic 10 else charge)
      employer := employer + count * charge
  guard ((lastWeek : Int) ≤ contribWeeks year && toEuro gross == adult.wages)
  return (toEuro employee, toEuro employer)

def classOneWeekBasisMissing (year : Nat) (household : HouseholdLine) (adult : Adult) (index : Nat) : Bool := Id.run do
  -- Social Security Act (Cap. 318) art. 5, First Schedule Part II item 3 (employment <8 hours/week is excepted),
  -- art. 7(2)(a) first proviso, Tenth Schedule Part I Category B; S.L. 452.139 (2026 weekly NMW EUR 229.44):
  -- Cap. 318 sets no annual-wage cutoff for Class 1 liability. For 2026, only explicit weekly-hour or payroll
  -- facts except an employee (<8 h/wk via soleJobBelowEight / soleJobPayroll?); retain 2022–2025 behavior unchanged.
  unless (2022 ≤ year && year ≤ 2025) && household.year == year && adult.age ≥ 18 && adult.age < 65 &&
      adult.wages > 0 && adult.selfEmployment == 0 && adult.pension == 0 do return false
  let some minimum := nmwWeekly18 year | return false
  unless (adult.wages * 100 + 50) * 40 < minimum * 8 * contribWeeks year do return false
  let person := ((TaxKernel.K.«adults».arr household.raw)[index]?).getD .null
  if TaxKernel.K.«mtDirectorFees».int person != 0 then return false
  let minutes := ((person.getObjVal? TaxKernel.K.«mtSoleJobWeeklyMinutes».name).bind Lean.Json.getNat?).toOption
  return !(minutes.any (fun count => 0 < count && count ≤ 10080)) && (soleJobPayroll? year household adult index).isNone

def classOneMissingNotice : String :=
  "Cap.318 art.5, First Schedule II.3 and art.7(1): Class One not assessed for the adult without weekly work facts. Annual wages cannot support the ordinary full-year eight-hour projection at the standard minimum wage. Employee and employer totals are partial, not an exemption; provide sole-job weekly minutes or actual pay periods."

def classOneUnassessedAdults (year : Nat) (household : HouseholdLine) : Nat :=
  (household.adults.zipIdx.filter fun (adult, index) => classOneWeekBasisMissing year household adult index).length

def article31Pension (household : HouseholdLine) (adult : Adult) (index : Nat) : Int :=
  if household.year != 2025 && household.year != 2026 then 0 else
    let person := ((TaxKernel.K.«adults».arr household.raw)[index]?).getD .null
    let award := (feeNat? person "mtArticle31SurvivorPension").getD 0
    if (award : Int) ≤ adult.pension then award else 0

/-- Cap. 318 arts. 2 and 10(1): ordinary residence for domestic Class Two is distinct from tax residence.
An express affiliation decision takes precedence; an unstated status on a tax nonresident is unknown. -/
def classTwoCoverage (household : HouseholdLine) (index : Nat) : Option Bool :=
  if household.year != 2025 && household.year != 2026 then some true else
    let person := ((TaxKernel.K.«adults».arr household.raw)[index]?).getD .null
    let fact := fun key => ((person.getObjVal? key).bind Lean.Json.getBool?).toOption
    match fact "mtClassTwoCoverageDetermination", fact "ordinarilyResident" with
    | some covered, _ => some covered
    | none, some resident => some resident
    -- N1 (30 Nov 2026), 2026 on: the household key `resident` (false = non-resident) is read as `taxResident` is
    | none, none => if fact "taxResident" == some false || (household.year == 2026 && fact "resident" == some false)
        then none else some true

/-- Cap. 123 arts. 4(1), 56(1)(c): ordinary domestic chargeable income of one nonresident.
The provisos (i)–(iv) and special treatments are not determined by the ordinary scale. -/
def nonresidentBase? (household : HouseholdLine) : Option (Int × Bool) := do
  guard (household.year == 2025 || household.year == 2026)
  let [adult] := household.adults | none
  let person ← (TaxKernel.K.«adults».arr household.raw)[0]?
  -- N1 (30 Nov 2026), 2026 on: `resident` false is read as `taxResident` false (Cap. 123 art. 56(1)(c))
  guard ((((person.getObjVal? TaxKernel.K.«taxResident».name).bind Lean.Json.getBool?).toOption == some false) ||
    (household.year == 2026 && ((person.getObjVal? TaxKernel.K.«resident».name).bind Lean.Json.getBool?).toOption == some false))
  guard (!household.married && adult.selfEmployment ≥ 0 && adult.wages ≥ 0 && adult.pension ≥ 0 &&
    household.rentalIncome ≥ 0 && household.dividends ≥ 0 && household.interest == 0 && household.capitalGains == 0 &&
    household.pensionContributions == 0 && household.charitable == 0 &&
    (household.int? "mtPartTime1").getD 0 == 0 && educationFees household 0 == 0)
  let text := fun key => ((person.getObjVal? key).bind Lean.Json.getStr?).toOption.getD ""
  let european := TaxKernel.K.«euEeaNational».bool person || text "mtArt56Status" == "euEeaNational" ||
    ["AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR", "DE", "GR", "HU", "IE", "IT",
     "LV", "LT", "LU", "MT", "NL", "PL", "PT", "RO", "SK", "SI", "ES", "SE", "IS", "LI", "NO"].contains
      (text "nationality").toUpper
  let source := (text "incomeSourceCountry").toUpper
  let ordinary := !european && (source == "" || source == "MT") && !TaxKernel.K.«mtNonresidentSpecialTreatment».bool person &&
    !TaxKernel.K.«inboundRegimeElected».bool person && TaxKernel.K.«wagesForWorkAbroad».int person == 0
  let pension := pensionInBase household.year { adult with pension := adult.pension - article31Pension household adult 0 }
  let rent := rentalCharge household (options household)
  return (adult.selfEmployment + adult.wages + pension + rent.ordinary, ordinary)

/-- Art. 56(1)(c), both years: “first €700 … 0c”, “next €2,400 … 20c”,
“next €4,700 … 30c”, “remainder … 35c” for each euro. -/
def nonresidentTaxCents (base : Int) : Int :=
  20 * min 2400 (pos (base - 700)) + 30 * min 4700 (pos (base - 3100)) + 35 * pos (base - 7800)

def outWith (args : List String) (c : HouseholdLine) : Out :=
  let classified := c.adults.zipIdx.map fun (adult, index) => (adult, article31Pension c adult index)
  let exempt := sumInts (classified.map (·.2))
  let forTax := if exempt == 0 then c else
    { c with adults := classified.map fun (adult, award) => { adult with pension := adult.pension - award } }
  let o := applicableComputation forTax (if args.contains "--euromod" then euromodOptions forTax else options forTax)
  let nonresident := nonresidentBase? c
  let nonresidentRent := if nonresident.any (·.2) then assessmentCents (rentalCharge c o).finalCents else 0 -- Cap. 123 art. 31D(2)-(3); S.L. 123.20 r. 2(ii).
  let r : Result := match nonresident with
    | none => compute forTax o
    | some (base, ordinary) =>
      let cents := if ordinary then assessmentCents (nonresidentTaxCents base) else 0
      { incomeTaxCents := cents + nonresidentRent, progressiveCents := cents, partTimeCents := 0, chargeable := [base],
        tables := [], prsUsed := 0 : Result }
  let oth := other c o
  let ss := c.adults.map (projectedSocialY c.year)
  let ordinaryC1 := sumInts (ss.map (·.c1))
  -- Social Security Act (Cap. 318) art. 7(2)(a) first proviso, Tenth Schedule Part I Category B; S.L. 452.139
  -- (2026 NMW EUR 229.44/wk): for 2026, part-time employees earning below weekly NMW may elect 10% of actual basic
  -- weekly wage; apply the 10% election when mtInsurablePartTimeElection is not stated, and honor explicit true/false.
  let elections := (TaxKernel.K.«adults».arr c.raw).map fun person =>
    match (person.getObjVal? TaxKernel.K.«mtInsurablePartTimeElection».name).bind Lean.Json.getBool? with
    | .ok b => b
    | .error _ => c.year == 2026
  let payrolls := c.adults.zipIdx.map fun (adult, index) => soleJobPayroll? c.year c adult index
  -- Cap. 318 art. 7(2)(a), Tenth Schedule I: the published 2025/2026 A/B tables start at “0.10” per week.
  let belowWeeklyTable := fun (adult : Adult) =>
    (c.year == 2025 || c.year == 2026) && adult.age ≥ 16 && adult.age < 65 &&
    adult.wages > 0 && weeklyCents adult.wages < 10
  let suppliedPayroll := classOneWeeklyEvidenceYear c.year && (TaxKernel.K.«adults».arr c.raw).any (fun person => (person.getObjVal? TaxKernel.K.«mtSoleJobPayPeriods».name).isOk && !(TaxKernel.K.«mtSoleJobPayPeriods».arr person).isEmpty)
  let current := c.adults.zipIdx.map fun (adult, index) =>
    if let some (employee, _) := (payrolls[index]?).join then
      { c1 := employee, c2 := 0 : Social }
    else if soleJobBelowEight c.year c index then
      socialY c.year { adult with wages := 0 }
    else
      let ordinary := socialY c.year adult
      { ordinary with c1 := if belowWeeklyTable adult || classOneWeekBasisMissing c.year c adult index then 0 else
          ordinary.c1 - class1ElectionReduction c.year adult ((elections[index]?).getD (c.year == 2026)) }
  let c1 := sumInts (current.map (·.c1))
  let unassessed := classOneUnassessedAdults c.year c
  let coveredClassTwo := fun (amounts : List Social) => sumInts (amounts.zipIdx.map fun (social, index) =>
    if classTwoCoverage c index == some true then social.c2 else 0)
  let c2 := coveredClassTwo current
  let n16 := (c.children.filter (·.age < 16)).length
  let children := (TaxKernel.K.«children».arr c.raw).toList
  let excludedWeeks := (children.map (article76ExcludedWeeks c.year)).sum
  let caInc := c.gross - c.dividends + (if o.dividendsDeclared then oth.divGross else c.dividends) - ordinaryC1 - coveredClassTwo ss
  let basis := allowanceAssessment? c
  let (means, employment) := basis.getD (caInc * 100, sumInts (c.adults.map (·.wages)) * 100)
  let ca := if excludedWeeks == 0 then childrenAllowanceAssessedCents c.year n16 means employment else
    let weekly := caWeeklyPerChildCentsY c.year (if caNmwFloorCentsApplies c.year means employment then 0 else means)
    toEuro (max 0 (contribWeeks c.year * Int.ofNat n16 - Int.ofNat excludedWeeks) * weekly)
  let isMarriedCouple := c.married && c.isCouple
  let tJoint := incomeTax forTax { o with separate := false }
  let tSep := incomeTax forTax { o with separate := true }
  let statedAllocation := isMarriedCouple && (c.year == 2025 || c.year == 2026) &&
    (responsibleSpouse c == 1 || responsibleSpouse c == 2 ||
     (TaxKernel.K.«adults».arr c.raw).any (fun person => TaxKernel.K.«mtDirectorFees».int person > 0))
  let eventGrant := sumInts ((children.filterMap (familyEventGrant? c)).eraseDups.map (·.2.2))
  let coursePayment := sumInts (children.map (annualCoursePayment c))
  let couple : List (String × Lean.Json) :=
    if isMarriedCouple then [Out.d "taxJointComputation" tJoint, Out.d "taxSeparateComputation" tSep,
      Out.d "separateSaves" (tJoint - tSep)] else []
  -- Cap. 123 arts. 49(1), 50(1): the responsible spouse "may elect in writing"; respect a stated filing choice.
  -- Cap. 123 art. 56 / Act VII of 2022 s.28: employment rebate (income 2022-2024).
  -- Married: one rebate on combined household employment income at married table thresholds (applied regardless of which path wins).
  -- Single/parent adult: per-person rebate on own employment income at own table thresholds.
  let totalEarn := sumInts (c.adults.map (fun a => a.wages + a.selfEmployment))
  let erMarriedCents := empRebateCents c.year .married totalEarn
  -- Cap. 123 art. 56 as amended by Act VII of 2022 s.28: single adult or single-table couple each
  -- receive a per-person rebate; parent-rate multi-adult households: no per-person rebate confirmed.
  let erSingleCents := match c.adults with
    | [a] => empRebateCents c.year (familyScope c (some 0)).table (a.wages + a.selfEmployment)
    | [_, _] =>
      -- Two unmarried adults: apply per-person rebate only if neither adult uses parent rates.
      let t0 := (familyScope c (some 0)).table
      let t1 := (familyScope c (some 1)).table
      if t0 == .parent || t1 == .parent then 0
      else sumInts (c.adults.zipIdx.map fun (a, i) =>
        empRebateCents c.year (familyScope c (some i)).table (a.wages + a.selfEmployment))
    | _ => 0
  let itax := if isMarriedCouple && (c.bool? "mtSeparate").isNone then
      max 0 (min tJoint tSep - toEuro erMarriedCents)
    else if nonresident.isSome then toEuro r.incomeTaxCents
    else max 0 (toEuro r.incomeTaxCents - toEuro erSingleCents)
  Out.make c "MT" "EUR" itax (employeeSocial := c1 + c2) (benefits := ca + eventGrant + coursePayment)
    (detail := [Out.d "taxableIncome" (sumInts r.chargeable),
                Out.d "taxBeforeCredits" (toEuro r.progressiveCents),
                Out.dStr "tables" (match nonresident with
                  | some (_, true) => "ordinary nonresident (art. 56(1)(c))"
                  | some (_, false) => "nonresident assessment not determined"
                  | none => if r.custodyParentRate then "parent (art. 56(1)(b)(v))" else String.intercalate "; " (r.tables.map Table.name)),
                Out.d "interestFinalTax" oth.interestWht, Out.d "rentFinalTax" (if nonresident.isSome then toEuro nonresidentRent else oth.rentFinal),
                Out.d "partTimeTax" (toEuro r.partTimeCents),
                Out.d "dividendGrossDeclared" oth.divGross, Out.d "dividendGrossTaxable" r.divTaxable,
                Out.d "dividendCreditRefundable" (toEuro (r.assessedDivCredit.getD (r.divTaxable * 35))),
                Out.d "prsCreditUsed" (toEuro r.prsUsed),
                Out.d "class1" c1, Out.d "class2" c2, Out.d "childrensAllowance" ca,
                Out.dBool "separateComputation" (isMarriedCouple && o.separate)] ++ couple ++
               (match nonresident with | some (base, true) => [Out.d "nonresidentTariffCents" (nonresidentTaxCents base)] | _ => []) ++
               (if exempt > 0 then [Out.d "article31PensionExempt" exempt] else []) ++
               (if r.educationFees > 0 then [Out.d "educationFeeDeduction" r.educationFees] else []) ++
               (if suppliedPayroll then [Out.d "classOnePayrollsUsed" (Int.ofNat (payrolls.filterMap id).length)] else []) ++
               (if unassessed > 0 then [Out.d "classOneUnassessedAdults" (Int.ofNat unassessed)] else []) ++
               (if (c.year == 2025 || c.year == 2026) && o.rentFinal && (c.raw.getObjVal? TaxKernel.K.«mtRentalLeases».name).isOk then
                 let rent := rentalCharge c o
                 [Out.d "ordinaryRentalReceipts" rent.ordinary, Out.d "leaseRebateCents" rent.rebateCents] else []) ++
               (if eventGrant > 0 then [Out.d "birthAdoptionGrant" eventGrant] else []) ++
               (if coursePayment > 0 then [Out.d "postSecondaryAllowance" coursePayment] else []) ++
               (if excludedWeeks > 0 then [Out.d "article76ExcludedChildWeeks" (Int.ofNat excludedWeeks)] else []) ++
               (if statedAllocation && o.separate then
                 [Out.d "art50Chargeable1" (r.chargeable[0]?.getD 0), Out.d "art50Chargeable2" (r.chargeable[1]?.getD 0)] else []) ++
               (if r.pensionRebateUsed > 0 then [Out.d "pensionRebateUsed" (r.pensionRebateUsed / 100)] else []) ++
               (if r.employmentDeduction > 0 then [Out.d "employmentIncomeDeduction" r.employmentDeduction] else []))
    (unsupported := (match nonresident with
      | some (_, true) => ["Cap. 123 arts. 4(1), 31D and 56(1)(c): ordinary Malta-source wages, net trade profit, taxable pension and chargeable rent. Final rent is separate. No EU/EEA proviso, treaty relief or special regime assumed unless identified."] ++
          (if c.dividends > 0 then ["Cap. 123 art. 68(1): household dividends are treated as distributions from a Maltese taxed account with no further tax. A different source, account, or separately claimed shareholder refund is not determined; it does not change the scale on the ordinary income."] else [])
      | some (_, false) => ["Cap. 123 art. 56(1)(c): no PIT estimate included for this nonresident profile. EU/EEA provisos (including the worldwide-income cap), source apportionment or special treatment require a separate determination; this is not an exemption."]
      | none => []) ++ (if c.year < 2022 then ["years before 2022 are computed with the 2022 (YA 2023) parameters: not modelled"] else []) ++
      (if unassessed > 0 then [classOneMissingNotice] else []) ++
      (if current.zipIdx.any (fun (social, index) => social.c2 > 0 && (classTwoCoverage c index).isNone) then
        ["Cap. 318 arts. 2 and 10(1): tax residence does not determine Class Two coverage. No Class Two estimate is included for the adult without ordinary residence or a stated affiliation decision; this is not an exemption."] else []) ++
      (if c.adults.zipIdx.any (fun (adult, index) => belowWeeklyTable adult && (payrolls[index]?).join.isNone &&
          !soleJobBelowEight c.year c index) then
        ["Cap. 318 art. 7(2)(a), Tenth Schedule I: annual wages project below the published weekly Class One table. No employee contribution estimate is included for that person without qualifying pay-period data; this is not an exemption."] else []) ++
      (if exempt > 0 then ["S.L.123.21 rule 2 and Schedule: the stated Cap.318 article 31 award remains in receipts but is not taxable pension income. Benefit entitlement and payment are not determined."] else []) ++
      (if (c.year == 2025 || c.year == 2026) && children.any (fun child =>
        let award := (child.getObjVal? TaxKernel.K.«mtChildAllowanceExclusion».name).toOption.getD .null
        feeNat? award "finalisedWeeks" != some 0 && ["basis", "awardYear", "finalisedWeeks"].any (fun key => (award.getObjVal? key).isOk)) then
        ["Cap.318 arts.76A,81,98: only finalised weeks without ordinary art.76 entitlement are removed for each child under 16. A qualifying care award or art.27 assistance is a separate transfer; its amount is not included. Missing, stale or inconsistent records leave the ordinary estimate unchanged."] else []) ++
      (if (c.year == 2025 || c.year == 2026) && children.any (fun child =>
        (child.getObjVal? TaxKernel.K.«mtPostSecondaryAttendance».name).toOption.any (fun attendance => TaxKernel.K.«awardYear».int attendance > 0)) then
        ["Cap.318 art.77A, Fourteenth Schedule VI C: one annual payment per eligible student living with the named parent. Report the student's age at assessment, current attendance and course year. Repeat or interrupted courses, competing claims and payment arrears are not determined."] else []) ++
      (if (c.year == 2025 || c.year == 2026) && (TaxKernel.K.«children».arr c.raw).any (fun child =>
        (child.getObjVal? TaxKernel.K.«mtSchoolFeeClaim».name).toOption.any (fun claim =>
          (feeNat? claim "otherSeparatedParentPaidCents").getD 0 > 0 || TaxKernel.K.«schoolOutsideNamedList».bool claim)) then
        ["Cap.123 art.14B(1),(3): named schools apportion the capped total between separately living contributors. Other qualifying schools use the claimant's certified payment. If these amounts differ and school-list status is missing or conflicting, the tuition deduction is not determined."] else []) ++
      (if c.year < 2025 then ["income " ++ toString c.year ++ " = YA " ++ toString (c.year + 1) ++ ": art. 56(1) tables in force before Act IX of 2025; Tenth and Fourteenth Schedules of the year (L.N. 232 of 2023 for 2022, L.N. 257 of 2023 for 2023, L.N. 10 of 2025 for 2024); dividend thresholds, PRS and part-time rules as in the 2024-06-30 text"]
       else (if c.year ≥ 2026 then [if statedFamilyScope c then "Income 2026 = YA 2027: Cap.123 art.56(1) as amended by Act III of 2026; the enhanced child schedules have additional conditions."
                  else "income 2026 = YA 2027: art. 56(1) of Act III of 2026 (nationality conditions of the tables with children taken as met); dividend thresholds retained"] else [])) ++
         (if suppliedPayroll then ["Cap.318 arts.2,3,5,7,8 and Tenth Schedule I: complete ordinary sole-job payrolls use actual disjoint contribution weeks, effective age, hours and weekly basic pay. Employee and employer sums are rounded separately. Inconsistent records do not establish insurable weeks. Special categories, early retirement, concurrent employers and prior welfare means are not reconstructed."]
          else if c.adults.zipIdx.any (fun (_, index) => soleJobBelowEight c.year c index) then
            ["Cap.318 art.5, First Schedule Part II item 3: mtSoleJobWeeklyMinutes is actual work for the sole employer in every calendar week. Under eight hours, no compulsory Class One applies, including when a reduced rate is elected. Class Two status on those wages, voluntary payments and prior means are not determined."]
          else if c.year < 2025 then [] else if elections.any id then ["Class One assumes ordinary insurable work for the full year; special student rates are not modelled. Class Two and Children's Allowance use earlier schedules."] else ["Class One assumes ordinary insurable work for the full year; no special student rate or part-time election. Class Two and Children's Allowance use earlier schedules."]) ++
      (if (c.year == 2025 || c.year == 2026) && c.adults.any (fun adult => adult.wages > 0 && adult.selfEmployment > 0) then
        ["Cap.318 arts.3,7,10,14: during a full year in ordinary insurable employment, trading profits do not create a concurrent Class Two contribution. An approved substitution, non-overlapping weeks and the claimant's prior-period contributions are not determined. A reduced employee rate requires the actual article 7 election."]
       else if elections.any id && suppliedPayroll then ["Cap.318 art.7(2)(a): for actual payroll periods the employee's election applies only to qualifying part-time employment; the employer pays the ordinary share."]
       else if elections.any id then ["Cap.318 art.7(2)(a): the stated employee election covers one otherwise insurable, full-year part-time job with uniform basic pay. Multiple jobs, concurrent self-employment and elections in prior means years are not modelled."] else []) ++ [
      "Children's Allowance supplement, in-work benefit, COLA additional benefit not modelled",
      (if c.year == 2025 || c.year == 2026 then "Ordinary pension exemption is per recipient. Pensioner set-offs exclude separate computations, joint assessments with two eligible pension recipients, and sole-custody special rates. Cap.123 arts.14B-14C: confirmed tuition and approved childcare receipts are assessed per payer and child. Jointly claimed facilitator costs, joint-name receipts, ordinary rent expenses and donations are not determined."
       else "deductions (school/childcare fees, rent expenses), donations, pension exemptions not modelled"),
      "capital gains on listed shares not chargeable (art. 5(6)(b))",
      "company tax on dividends (35 %) is not in incomeTax; declared dividends show the refundable credit"] ++
      (if (c.year == 2025 || c.year == 2026) && o.rentFinal && (c.raw.getObjVal? TaxKernel.K.«mtRentalLeases».name).isOk then
        ["Cap.123 art.31D and S.L.123.201: one individual lessor, all current gross rents. Commercial tenements and clubs require an unrelated tenant. Only registered long private leases with contract terms and a filed claim receive a day-proportional rebate, limited to tax on that lease. Unclassified receipts and incomplete or duplicate schedules fall back to ordinary assessment. Ordinary expenses, multiple lessors and amended or disputed claims are not determined."] else []) ++
      (if 2022 ≤ c.year && c.year ≤ 2024 && !c.children.isEmpty then ["Cap.123 art.56(1)(b), ordinary parent rates: custody or qualifying maintenance is personal to the claimant. Where relationships and occupation are not stated the dependent-child assumption is used. For a child stated to be gainfully occupied (mtGainfullyOccupied), mtOwnIncomeCents must establish the limit. Pay alone does not establish which adult qualifies."] else []) ++
      (if statedFamilyScope c then ["Cap.123 art.56(1): custody or art.12(1)(t) maintenance is assessed per adult; full-time education extends the ordinary age test through 23. Unstated relationships retain the domestic dependent-child assumption. From 2026 enhanced rates require EU/EEA nationality of the taxpayer or spouse, or qualifying long-term status and Malta birth and residence of each counted child. With no relevant status stated the domestic national profile is assumed. The separate sole-custody certificate must cover the same child, including income, maintenance and co-residence conditions. Custody, certified relationships and studies are not independently verified."] else []) ++
      (if statedAllocation then
        ["Cap.123 arts.49-50: a written separate computation excludes office directors' fees from each spouse's qualifying earnings. Included fees must not overlap registered part-time pay or exceed wages. Other assessable income goes to the higher qualifying earner, or on a tie to the elected responsible spouse (mtResponsibleSpouse, 1 or 2; first assumed on an unspecified tie). Neither passive income nor directors' fees alone establish qualifying income of the other spouse. Separate returns, benefit-only emoluments and pension source are not determined."] else []) ++
      (if (c.year == 2025 || c.year == 2026) && children.any (fun child =>
         ((child.getObjVal? TaxKernel.K.«mtPublicRegistryEvent».name).bind Lean.Json.getObj?).toOption.any (fun record => !record.isEmpty)) then
        ["Cap.318 art.85(9): one national grant per reported registered birth or adoption, separate from the recurring allowance. Only same-year event, registration and claim with the identified parent's registered order, qualifying status and continuous ordinary residence immediately before claim are computed. Unresolved claims, cross-year events and international coordination are not determined."] else []) ++
      (if (c.year == 2025 || c.year == 2026) && (o.partTime1 > 0 || o.partTime2 > 0) then
        ["Cap.123 art.90A and S.L.123.39: registered pay assumes qualifying work, hours and payer; other wages and pension stand for registered full-time work and taxable pension. mtPartTimeStudy states full-time instruction or a qualifying apprenticeship. mtPartTimeFamilyPayer identifies the r.3(2) exclusion when relying solely on a spouse. mtPartTimeOrdinaryReturn declares all own part-time income under art.90A(2); liability excludes settlement of earlier withholding. Separate returns, mixed payers and FS4 withholding notices are not determined."] else []) ++
      (if 2022 ≤ c.year && c.year ≤ 2026 && n16 > 0 then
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
        [if (firstRetirementPayment? c).isSome then
          "Cap.123 art.57 and S.L.123.163 rr.4-8: the dated allocation identifies each adult's contributions on the licence holder's certificate, not whose assets funded them. Each has a separate credit limit. Age is the age at payment."
         else "Retirement contributions are treated as certified qualifying payments; age is the age at payment. A two-adult household total does not identify the contributor and is split equally."] else []) ++
      (if (c.year == 2025 || c.year == 2026) && c.interest > 0 then
        ["Resident household: interest not identified as qualifying in mtInterestSources enters ordinary assessment. Non-resident exemptions, foreign remittance, bearer-account relief and credits on an article 42 determination are not computed."] else []))

def out (c : HouseholdLine) : Out := outWith [] c

def country : Country :=
  { code := "MT", name := "Malta", currency := "EUR", year := "2025 (YA 2026)", compute := out, computeWith := outWith }

end MtTax

-- B5 statute tests: begin (cents a week; expected values by arithmetic from the anchored amounts (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (SSA (Cap. 318) art. 2 "self-occupied": earnings "exceeding €910 per annum", via anchor anchor_MtTax_c2Exempt; Tenth Schedule Part III (L.N. 10 of 2025): SA "less than €12,028.92": €34.70; SB "the weekly equivalent of 15% of their annual net earnings calculated to the nearest cent"; SC €79.84 (born 1962 or after), via anchor anchor_MtTax_class2_2025): net earnings €910 / €911 / €12,028 / €12,029 / €20,000 / €100,000 at age 40; €20,000 with €30.00 Class One paid; age 65
#guard MtTax.class2Weekly 40 910 0 == 0
#guard MtTax.class2Weekly 40 911 0 == 3470
#guard MtTax.class2Weekly 40 12028 0 == 3470
#guard MtTax.class2Weekly 40 12029 0 == 3470
#guard MtTax.class2Weekly 40 20000 0 == 5769
#guard MtTax.class2Weekly 40 100000 0 == 7984
#guard MtTax.class2Weekly 40 20000 3000 == 4984
#guard MtTax.class2Weekly 65 20000 0 == 0
-- provenance: statute (SSA Fourteenth Schedule Part VI (L.N. 10 of 2025) Table A: "6.5% for each such child" on the difference between €27,006.12 and the reckonable income, income below €7,741.12 taken as €7,741.12, paid weekly (1/52); Table B: "€8.66 per week" minimum, via anchor anchor_MtTax_childrenAllowanceA_2025): income €0 / €20,000 / €25,000 / €27,007, cents a week per child
#guard MtTax.caWeeklyPerChild 0 == 2408
#guard MtTax.caWeeklyPerChild 20000 == 876
#guard MtTax.caWeeklyPerChild 25000 == 866
#guard MtTax.caWeeklyPerChild 27007 == 866
-- provenance: statute (ITA (Cap. 123) art. 31D (1): final tax on rents from tenements "at the rate of fifteen per cent" of the gross rent, via anchor anchor_MtTax_rentFinalBp; without the election the rent stays ordinary income): gross rent €10,000 with and without the election, 2026, no lease detail
#guard (MtTax.rentalCharge { id := "m", year := 2026, rentalIncome := 10000 } { rentFinal := true }).finalCents == 150000
#guard (MtTax.rentalCharge { id := "m", year := 2026, rentalIncome := 10000 } { rentFinal := true }).ordinary == 0
#guard (MtTax.rentalCharge { id := "m", year := 2026, rentalIncome := 10000 } {}).ordinary == 10000
#guard (MtTax.rentalCharge { id := "m", year := 2026, rentalIncome := 10000 } {}).finalCents == 0
-- B5 statute tests: end
