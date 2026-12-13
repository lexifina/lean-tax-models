import RsTax.Params

/-!
# Serbia 2025: salary tax (schedular, monthly), capital income tax, employee contributions; the annual tax as a
function of the average annual salary

Serbia taxes each kind of income on its own (ЗПДГ чл. 3-4: by withholding, assessment or self-assessment) and then
levies an annual tax (чл. 87-89) on the sum of some kinds above three average annual salaries: a schedular system with
an overlay **without credit** (kernel `overlayTax`, World). The overlay needs the 2025 average annual salary, which
the model could not cite; it is computed only when the household line gives `"rs_avgAnnualSalary"` (an input field,
default absent) and is otherwise listed in `unsupported`.

Salary tax: 12 equal monthly wages; each month 10 % of (wage − 28 423) (чл. 15а, 16), not below 0.
Employee contributions: 19,9 % (14 % ПИО + 5,15 % здравство + 0,75 % незапосленост; Закон о доприносима чл. 44).
* Maximum monthly base (чл. 41-42; 656 425 RSD in 2025, Сл. гласник РС 99/2024): applies unconditionally, including
  for part-month or part-time work (чл. 41 ст. 3: "Када је период за који се обрачунава допринос краћи од месец дана
  или када запослени ради са скраћеним или непуним радним временом, а испуњени су услови за примену највише месечне
  основице доприноса, обрачун доприноса се врши на износ највише месечне основице доприноса.").
* Minimum monthly base (чл. 36-37, 39-40; 45 950 RSD in 2025, Сл. гласник РС 99/2024): pro-rated when the period is
  shorter than a month or reduced hours by disability (чл. 39 ст. 1-3: "сразмерни износ најниже месечне основице
  доприноса... сразмерно броју дана, односно броју часова рада у месецу за који постоји обавеза обрачуна доприноса")
  or part-time with two or more employers (чл. 40 ст. 2-3); full minimum base applies to full-time or single-employer
  single-employer full-month work (чл. 36, чл. 40 ст. 1). The existing twelve-month single-employer wage
  calculation applies this minimum by default. `"rs_workingTimeBp"` supplies a proportional exception;
  separate employment months and employers are not represented.
-/

namespace RsTax
open TaxKernel

def months : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
def monthOf (annual : Int) (m : Int) : Int := annual * m / 12 - annual * (m - 1) / 12

def pensionCapMonth (m : Int) : Int := if m == 1 then pensionExemptJan else pensionExemptFebDec

def salaryTaxMonthWithPen (g pen : Int) (m : Int) : Int :=
  let penEx := min (pensionCapMonth m) (pos pen)
  divR .halfUp (pos (g - monthlyNonTaxable - penEx) * wageRate) BP

def salaryTaxMonth (g : Int) : Int := divR .halfUp (pos (g - monthlyNonTaxable) * wageRate) BP

def salaryTaxWithPen (w pen : Int) : Int :=
  if w ≤ 0 then 0 else sumInts (months.map fun m => salaryTaxMonthWithPen (monthOf w m) (monthOf (pos pen) m) m)

def salaryTax (w : Int) : Int := salaryTaxWithPen w 0

/-- Allocate household `pensionContributions` across wage-earning adults (ZPDG art. 21a(1)(2) applies only to payroll-withheld contributions from wages). -/
def penForAdult (c : HouseholdLine) (i : Nat) : Int :=
  let p := pos c.pensionContributions
  if p == 0 then 0
  else
    let earners := (c.adults.zipIdx.filter fun (a, _) => 0 < a.wages).map (·.2)
    match earners with
    | [k] => if i == k then p else 0
    | k1 :: k2 :: _ => if i == k1 then half1 p else if i == k2 then half2 p else 0
    | [] => 0

def workingTimeBp? (c : HouseholdLine) : Option Int :=
  match c.int? "rs_workingTimeBp" with
  | some bp => some (min BP (max 0 bp))
  | none => if c.bool? "rs_fullTime" == some true then some BP else none

def contribBaseMonth (floorBp? : Option Int) (g : Int) : Int :=
  match floorBp? with
  | some bp => min maxMonthlyBase (max (divR .halfUp (minMonthlyBase * bp) BP) g)
  -- ZDOSO чл. 36: "Месечна основица доприноса не може бити нижа од најниже месечне основице доприноса."
  -- Чл. 40 ст. 1: single-employer part-time work also uses the full minimum in this twelve-month wage calculation.
  | none => min maxMonthlyBase (max minMonthlyBase g)

def contribMonth (floorBp? : Option Int) (g : Int) : Int :=
  let b := contribBaseMonth floorBp? g
  divR .halfUp (b * pioEmployee) BP + divR .halfUp (b * healthEmployee) BP + divR .halfUp (b * unemploymentEmployee) BP

def contrib (floorBp? : Option Int) (w : Int) : Int :=
  if w ≤ 0 then 0 else sumInts (months.map fun m => contribMonth floorBp? (monthOf w m))

def belowFloor (w : Int) : Bool :=
  0 < w && months.any (fun m => monthOf w m < minMonthlyBase)

/-- ZPDG чл. 87-89: annual citizens' income tax for one person given `A` (average annual salary),
`earnedNet` (net wages less wage tax & employee SSC + net book-keeping self-employment profit less 10 % PIT, чл. 87 ст. 2 т. 1-2 & ст. 3,
eligible for the under-40 additional 3×A reduction of чл. 87 ст. 4-5), `otherNet` (net rental income less 20 % tax, чл. 87 ст. 2 т. 4 & ст. 3,
NOT eligible for under-40 reduction), `under40` (age < 40 on 31 Dec, чл. 87 ст. 4), and `deps` (dependants claimed, чл. 88). -/
def annualForTax (A earnedNet otherNet : Int) (under40 : Bool) : Int :=
  let earnedAfterYoung := if under40 then pos (pos earnedNet - min (pos earnedNet) (3 * A)) else pos earnedNet
  pos (earnedAfterYoung + pos otherNet - 3 * A)

def annualTaxSplit (A earnedNet otherNet : Int) (under40 : Bool) (deps : Int) : Int :=
  let forTax := annualForTax A earnedNet otherNet under40
  let ded := min (divR .halfUp (forTax * 5000) BP) (divR .halfUp (A * 4000) BP + deps * divR .halfUp (A * 1500) BP)
  let base := pos (forTax - ded)
  let s := Schedule.ofList [(0, 1000), (6 * A, 1500)]
  divR .halfUp (s.ticks base) BP

def annualTax (A netInc : Int) (under40 : Bool) (deps : Int) : Int :=
  annualTaxSplit A netInc 0 under40 deps

def annualTotal (A : Int) (floorBp? : Option Int) (c : HouseholdLine) (rentT : Int) : Int :=
  let rentNetTotal := pos (divR .halfUp (pos c.rentalIncome * (BP - rentCosts)) BP - rentT)
  let rentFor (i : Nat) : Int :=
    if c.adults.length ≥ 2 then (if i == 0 then half1 rentNetTotal else if i == 1 then half2 rentNetTotal else 0)
    else (if i == 0 then rentNetTotal else 0)
  let perAdult := c.adults.zipIdx.map fun (a, i) =>
    let seTax := divR .halfUp (pos a.selfEmployment * selfRate) BP
    let salA := salaryTaxWithPen a.wages (penForAdult c i)
    let earnedNet := pos (a.wages - salA - contrib floorBp? a.wages) + pos (pos a.selfEmployment - seTax)
    let otherNet := rentFor i
    (i, earnedNet, otherNet, decide (a.age < 40), annualForTax A earnedNet otherNet (decide (a.age < 40)))
  -- ZPDG чл. 88 ст. 3: only one family member claims dependant deductions; assign to the adult with highest forTax
  let depIdx : Nat := (perAdult.foldl (fun best row => if row.2.2.2.2 > best.2 then (row.1, row.2.2.2.2) else best) (0, 0)).1
  let deps : Int := c.nChildren
  sumInts (perAdult.map fun (i, en, on, u40, _) =>
    annualTaxSplit A en on u40 (if i == depIdx then deps else 0))

def out (c : HouseholdLine) : Out :=
  let ws := c.adults.map (·.wages)
  let floorBp? := workingTimeBp? c
  let sal := sumInts (c.adults.zipIdx.map fun (a, i) => salaryTaxWithPen a.wages (penForAdult c i))
  let soc := sumInts (ws.map (contrib floorBp?))
  let selfT := sumInts (c.adults.map fun a => divR .halfUp (pos a.selfEmployment * selfRate) BP)
  let capT := divR .halfUp ((pos c.interest + pos c.dividends + pos c.capitalGains) * capitalRate) BP
  let rentT := divR .halfUp (pos c.rentalIncome * (BP - rentCosts) * rentRate) (BP * BP)
  let avgA : Int := (c.int? "rs_avgAnnualSalary").getD avgAnnualSalary
  let annual := annualTotal avgA floorBp? c rentT
  let unsup :=
    (if annual > 0 then ["annual citizens' income tax (ZPDG art. 87-89, 2025 A = 1 813 032 RSD): optional alternative-investment-fund credit (art. 89a, up to 50 % of investment/tax) and SSC refund add-back (art. 87(6)) not modelled"] else []) ++
    (if floorBp?.isNone && ws.any belowFloor then ["monthly wage calculation uses twelve single-employer months and the minimum base (Zakon o doprinosima arts. 36, 40(1)); rs_workingTimeBp supplies the proportional base under arts. 39, 40(2)-(3); separate employment months and employers are not represented"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: taxed at 10 % on the amount given as taxable profit (art. 33, 38); lump-sum regime (paušalno, art. 40) not modelled (2300 self-employed SSC computed in global/2.0 Social)"] else []) ++
    (if c.interest != 0 then ["interest: taxed at 15 %; interest on dinar deposits and state bonds is exempt (art. 65): not distinguished"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pension: compulsory-insurance pensions are exempt (art. 9 (1) 17); others not modelled"] else []) ++
    (if c.pensionContributions > 0 && !(ws.any (· > 0)) then ["pensionContributions: ZPDG art. 21a(1)(2) salary-tax exemption (8 101/8 449 RSD/mo in 2025; 8 449/8 677 in 2026) applies only to contributions withheld from wages by an employer; no wage income present"] else [])
  Out.make c "RS" "RSD" (sal + selfT + capT + rentT) (surtaxes := [("annualCitizensIncomeTax", annual)])
    (employeeSocial := soc)
    (detail := [Out.d "salaryTax" sal, Out.d "selfEmploymentTax" selfT, Out.d "capitalIncomeTax" capT, Out.d "rentTax" rentT,
                Out.d "taxableIncome" (sumInts (c.adults.zipIdx.map fun (a, i) =>
                  let penA := penForAdult c i
                  let penEx := if a.wages ≤ 0 || penA ≤ 0 then 0 else sumInts (months.map fun m => min (pensionCapMonth m) (monthOf penA m))
                  pos (a.wages - 12 * monthlyNonTaxable - penEx))),
                Out.dStr "note" "schedular: 10 % salary tax on pay less 28 423 a month; capital income 15 %; rent 20 % of 75 %; the annual tax is an overlay without credit"])
    (unsupported := unsup)

def country : Country :=
  { code := "RS", name := "Serbia (porez na zarade, porez na prihode od kapitala, doprinosi; godišnji porez)",
    currency := "RSD", year := "2025", compute := out }

-- 2025 employee SSC guards: чл. 36, 40(1) default monthly minimum; proportional exception and general ceiling retained.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard contrib none 10000 == 109728
#guard contrib none 360000 == 109728
#guard contrib (some BP) 360000 == 109728
#guard contrib (some 5000) 120000 == 54864
#guard contrib none 10000000 == 1567548
-- 2025 annual citizens' income tax guards (ZPDG art. 87-89; official 2025 A = 1 813 032 RSD, PURS April 2026 guide)
-- Official PURS p. 10 worked example: taxable base 12 950 452 -> 1 087 819 + 310 839 = 1 398 658
-- provenance: official-example (cited, unverified)
#guard divR .halfUp ((Schedule.ofList [(0, 1000), (6 * avgAnnualSalary, 1500)]).ticks 12950452) BP == 1398658
-- Wage 10M age 45 (net 7 466 560, forTax 2 027 464, ded 725 213, base 1 302 251 -> 130 225) vs age 35 (<40 -> 0)
#guard annualTotal avgAnnualSalary none { id := "a1", adults := [{ age := 45, wages := 10000000 }] } 0 == 130225
#guard annualTotal avgAnnualSalary none { id := "a2", adults := [{ age := 35, wages := 10000000 }] } 0 == 0
-- Rental income 10M (rentT = 1 500 000, rentNet = 6 000 000): under-40 reduction does NOT apply to rental income (art. 87(4)) -> 28 045
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualTotal avgAnnualSalary none { id := "a3", adults := [{ age := 35, wages := 0 }], rentalIncome := 10000000 } 1500000 == 28045
-- Max household dev wage 5 450 000 (net ~3.85M < 5 439 096) -> 0
#guard annualTotal avgAnnualSalary none { id := "a4", adults := [{ age := 50, wages := 5450000 }] } 0 == 0

-- 2025 ZPDG art. 21a(2) voluntary pension salary-tax exemption guards (Jan 8 101, Feb-Dec 8 449; annual cap 101 040; SSC unchanged)
-- Wage 1 200 000 (100k/mo): without pen -> 12 * 7 158 = 85 896; with pen 120 000 (10k/mo >= cap) -> Jan (100000-28423-8101)*10%=6348, Feb-Dec 11*(100000-28423-8449)*10%=11*6313=69443 -> total 75 791
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard salaryTaxWithPen 1200000 0 == 85896
#guard salaryTaxWithPen 1200000 120000 == 75791
-- With pen 60 000 (5k/mo < cap) -> 12 * (100000-28423-5000)*10% = 12 * 6 658 = 79 896
#guard salaryTaxWithPen 1200000 60000 == 79896

end RsTax
