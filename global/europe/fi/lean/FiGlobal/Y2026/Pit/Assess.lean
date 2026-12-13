import FiGlobal.Y2026.Pit.Params
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `FiTax/Assess.lean` by y2026/tools/pit_copy.py (namespace FiTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Finland 2025: one person's assessment, provision by provision (cents)

Order of the assessment (TVL):
1. net earned income (puhdas ansiotulo): earned income − tulonhankkimisvähennys (95 §);
2. deductions from net earned income in state *and* municipal taxation (chapter heading before 96 §, "Puhtaasta
   ansiotulosta valtion- ja kunnallisverotuksessa tehtävät vähennykset"): compulsory contributions (96 §),
   eläketulovähennys (100 §), perusvähennys (106 §, "edellä mainittujen vähennysten jälkeen") → taxable earned income,
   the same base for state tax, municipal tax, church tax and the health-care contribution (sairaanhoitomaksu);
   the ansiotulovähennys (105 a §) was repealed by 702/2024 from 2025;
3. state tax by the 2025 scale (Asteikkolaki 701/2024) + eläketulon lisävero (124 § 4 mom);
4. työtulovähennys (125 §) first against the state earned-income tax, the rest against municipal tax,
   sairaanhoitomaksu and church tax "näiden verojen suhteessa";
5. capital income tax 30/34 % (124 § 2 mom); alijäämähyvitys (131-134 §);
6. yleisradiovero (separate act), employee contributions.
Rounding: every tax is computed exactly in cent × basis points and rounded half up to the cent (convention: the
statute does not say; it reproduces the OECD's and Kela's published cents).
-/

namespace FiTax26
open TaxKernel

/-- `bp` of `x` cents, rounded half up to the cent. -/
def pctOf (bp x : Int) : Int := divR .halfUp (bp * x) BP

/-- One adult's facts (amounts in cents). -/
structure Person where
  age : Nat := 40
  wages : Int := 0
  selfEmp : Int := 0
  pension : Int := 0
  /-- earned-income part of unlisted dividends (TVL 33 b § 2 mom) -/
  earnedDiv : Int := 0
  /-- net capital income (may be negative: a deficit, TVL 60 §) -/
  capital : Int := 0
  /-- minor children of whom the person is a guardian at the end of the year (TVL 125 § 4 mom) -/
  kids : Nat := 0
  /-- no spouse in the sense of the TVL and sole guardian (doubles the child increase) -/
  sole : Bool := false
  /-- YEL coverage, rather than employee TyEL/unemployment coverage. -/
  yel : Bool := false
  /-- Separately confirmed, constant full-year YEL work income in cents;
  household input validation is in yelDailyBaseOf. SVL 18:13, 18:15, 11:4. -/
  yelWorkIncome : Option Int := none
  yelYear : Nat := 2025
  /-- Policy year for the distributable business-income deduction. -/
  taxYear : Nat := 2025
  /-- Final-source-taxed interest in the capital cash aggregate, excluded from
  Yle's income-tax-income base (1341/1990 §3; 484/2012 §2(1)). -/
  yleExcludedInterest : Int := 0
  /-- TyEL72 insurance remuneration in cents, after contribution-law coverage
  tests. TVL96 deducts the resulting actual statutory employee contribution.
  Source/provenance in Household.pensionBaseOf; absent uses ordinary wages. -/
  pensionWages : Option Int := none
  /-- Confirmed unemployment-insurance salary in cents,555/1998 section19;
  TVL96(1) deducts the statutory contribution. See Household.unemploymentBaseOf. -/
  unemploymentWages : Option Int := none
  /-- Confirmed daily-allowance-insurance wages in cents, SVL 1224/2004 18:15, 17-18;
  TVL 96(1) deducts the statutory contribution. See Household.dailyBaseOf. -/
  dailyWages : Option Int := none
  deriving Repr, Inhabited

/-- Rates that depend on the municipality and congregation. -/
structure Rates where
  municipal : Int := helsinkiRate
  church : Int := 0
  deriving Repr, Inhabited

/- Earned income from work (the base of the työtulovähennys, TVL 125 § 1 mom: palkkatulot, other work income,
"ansiotulona verotettavan osingon"). -/
/-- TVL30a(4), wording21.12.2016/1323: "vähennetään yrittäjävähennyksenä
viisi prosenttia" of "30 §:n 1 momentissa tarkoitetusta jaettavasta yritystulosta".
This earned-business-income profile supplies distributable profit after business
losses, before the personal deduction; capital allocation remains outside it.
Official https://www.finlex.fi/fi/lainsaadanto/1992/1535, current source fetched
2026-11-27, SHA2562b8528fbcddad5955f23140d22334d98baaf3e0ae47514f0241872317fbcd257.
Only the owned2025/2026 keys; earlier business-input conventions are unchanged. -/
def entrepreneurDed (p : Person) : Int :=
  if p.taxYear == 2025 || p.taxYear == 2026 then pctOf 500 (pos p.selfEmp) else 0 -- "viisi prosenttia";2025/2026.

-- TVL 119 § 1-2 mom. (as in FiTax/Assess.lean; OWN5, 29 Nov 2026, LR7 REVIEW 0d3c796a880f): a business loss is not
-- deducted from wages or other earned income (carried forward against business income, or on claim from capital income
-- under 59 §; neither modelled). 2026: the 2025 text (finlex copy of 3 Jul 2025) carried, not read for 2026.
def Person.work (p : Person) : Int := p.wages + pos p.selfEmp - entrepreneurDed p + p.earnedDiv

/-- TVL 95 § 1 mom 1 k: 750 €, at most the wages. -/
def expenseDed (p : Person) : Int := min (pos p.wages) expenseDeduction

/-- Net earned income, puhdas ansiotulo (TVL 30 §; no actual expenses claimed). -/
def netEarned (p : Person) : Int := p.wages - expenseDed p + pos p.selfEmp - entrepreneurDed p + p.pension + p.earnedDiv -- TVL30a(4); dailyBase retains gross business income.

/-! ## Employee contributions (deductible, TVL 96 §) -/

/-- A flat employee contribution on the whole base (kernel `Contribution`, no ceiling), rounded half up to the cent. -/
def flatContribution (name : String) (rate : Int) : Contribution :=
  { name, sched := Schedule.flat rate, round := Rule.unitHalfUp }

/-- TyEL employee contribution, 7,15 % (8,65 % at 53-62), on wages; ages 17-67 (insurance obligation from 17,
its end depends on the year of birth: 68 for the cohorts in working age). -/
def tyel (p : Person) : Int :=
  if p.yel || p.age < 17 || p.age ≥ 68 then 0
  else (flatContribution "TyEL" (if 53 ≤ p.age ∧ p.age ≤ 62 then tyelRate53 else tyelRate)).amount (p.pensionWages.getD p.wages)

/-- Employee unemployment insurance contribution 0,59 %, ages 18-64. -/
def unemployment (p : Person) : Int :=
  if p.yel || p.age < 18 || p.age ≥ 65 then 0 else (flatContribution "työttömyysvakuutusmaksu" unemploymentRate).amount (p.unemploymentWages.getD p.wages) --555/1998 section19;2025/2026.

/-- The daily-allowance base: wages (or confirmed insured wages) and self-employment income (SVL 18:15, 17-18). -/
def dailyBase (p : Person) : Int := pos (p.dailyWages.getD p.wages) + pos p.selfEmp

/-- Päivärahamaksu 0,84 % of the whole base, nothing below 16 862 €: a kernel `Contribution` with an
all-or-nothing floor (a notch: `Theorems.daily_notch`). -/
def dailyContribution : Contribution :=
  { name := "päivärahamaksu", sched := Schedule.flat dailyAllowanceRate, floor := dailyAllowanceLimit,
    round := Rule.unitHalfUp }

-- provenance: property (well-formedness of the parameter record)
theorem dailyContribution_valid : TaxKernel.Contribution.wf dailyContribution = true := by decide

/-- SVL 1224/2004 18:15 and 11:4: "Yrittäjätulona huomioidaan ... vahvistettu työtulo."
The covered full-year proprietor uses confirmed work income, independently of trading profit.
Keep dailyBase for the existing medical assessment; that separate base is outside this rule. -/
def dailyInsuranceBase (p : Person) : Int :=
  if p.yel then pos (p.dailyWages.getD p.wages) + pos (p.yelWorkIncome.getD p.selfEmp) else dailyBase p

/-- YEL proprietor's additional daily-allowance share, 2025, in basis points of
confirmed work income: 0,20 % (Vero social-insurance table, column 2025). -/
def yelSupplementRate2025 : Int := 20

/-- VNA 1026/2025: "Yrittäjältä vuonna 2026 perittävä yrittäjän lisärahoitusosuus on
0,23 prosenttia" (in force 1.1.2026), in basis points. -/
def yelSupplementRate2026 : Int := 23

/-- SVL 18:13: "Yrittäjän lisärahoitusosuutta peritään päivärahamaksun lisäksi
vakuutetulta, jolla on voimassa ... vakuutus." No ordinary daily-allowance floor.
Official Vero social-insurance table (updated 8.12.2025), source hash
8bcd6f407e8e9bfd; full URL, hash and conditions in ownfi/X114_conditions.md. -/
def yelDailySupplement (p : Person) : Int :=
  if !p.yel || p.age < 18 || p.age ≥ 68 then 0 else
  let rate := if p.yelYear = 2025 then yelSupplementRate2025 -- "YEL-yrittäjän päivärahamaksun korotus": 0,20 % (2025).
    else if p.yelYear = 2026 then yelSupplementRate2026 -- VNA 1026/2025: 0,23 % (2026).
    else 0
  pctOf rate (pos (p.yelWorkIncome.getD 0))

def dailyAllowance (p : Person) : Int :=
  if p.age ≥ 68 then 0 else
  let normal := if p.yelWorkIncome.isSome && p.yelYear == 2026 then
    -- Vero 2026: "Vakuutetun päivärahamaksu" 0,88 %, "17 255 euroa tai enemmän".
    ({ name := "päivärahamaksu", sched := Schedule.flat 88, floor := 1725500,
       round := Rule.unitHalfUp } : Contribution).amount (dailyInsuranceBase p)
    else dailyContribution.amount (dailyInsuranceBase p)
  normal + yelDailySupplement p

/-- The deductible contributions of TVL 96 § 1 mom. -/
def contributions (p : Person) : Int := tyel p + unemployment p + dailyAllowance p

/-! ## Deductions from net earned income -/

/-- TVL 100 §: eläketulovähennys = full amount (11 030 €), at most the pension, less 51 % / 19,6 % of the net earned
income above the full amount. -/
def pensionDed (p : Person) : Int :=
  if p.pension ≤ 0 then 0
  else min p.pension (pos (pensionDeductionFull - pensionReduction.tax Rule.unitHalfUp (netEarned p))) -- TVL100: reduce prescribed full amount, then cap final deduction at pension; official annual Vero source in Xf554_conditions.md.

/-- Income left after the deductions that come before the perusvähennys. -/
def beforeBasic (p : Person) : Int := pos (netEarned p - contributions p - pensionDed p)

/-- TVL 106 §: perusvähennys = min(income, 4 115 − 18 % of the income above 4 115). -/
def basicDed (inc : Int) : Int := min (pos inc) (basicTaper.amount inc)

/-- Taxable earned income (verotettava ansiotulo), the same in state and municipal taxation. -/
def taxableEarned (p : Person) : Int := pos (beforeBasic p - basicDed (beforeBasic p))

/-! ## Taxes before credits -/

/-- State tax on taxable earned income (Asteikkolaki 701/2024). -/
def stateTax (ti : Int) : Int := stateSchedule.tax Rule.unitHalfUp ti

/-- Eläketulon lisävero (TVL 124 § 4 mom): 5,85 % of pension − eläketulovähennys above 47 000 €. -/
def pensionSurtax (p : Person) : Int :=
  pctOf pensionSurtaxRate (pos (p.pension - pensionDed p - pensionSurtaxThreshold))

/-- Municipal tax (TVL 130 §; none if the income is under 10 €). -/
def municipalTax (r : Rates) (ti : Int) : Int := if ti < municipalMinIncome then 0 else pctOf r.municipal ti

/-- Sairaanhoitomaksu: 1,06 % of the taxable earned income, + 0,39 % of the part above the daily-allowance base. -/
def medical (p : Person) (ti : Int) : Int :=
  pctOf medicalRate ti + pctOf medicalExtraRate (pos (ti - dailyBase p))

/-- TVL 125 §: työtulovähennys = min(18 % of work income, 3 225 € + increases) − 2,22 % / 3,44 % of the net earned
income above 24 250 / 42 550 €, never below 0. `age` is the age at the end of 2025: "täyttänyt 65 vuotta ennen
verovuoden alkua" ⇔ age ≥ 66. -/
def workCreditMaxOf (p : Person) : Int :=
  workCreditMax + (if p.age ≥ 66 then workCreditAge65 else 0)
    + workCreditChild * p.kids * (if p.sole then 2 else 1)

def workCredit (p : Person) : Int :=
  pos (min (pctOf workCreditRate (pos p.work)) (workCreditMaxOf p) - workCreditTaper.tax Rule.unitHalfUp (netEarned p))

/-- Capital income tax (TVL 124 § 2 mom). -/
def capitalTax (p : Person) : Int := capitalSchedule.tax Rule.unitHalfUp (pos p.capital)

/-- Yleisradiovero (2 §): 2,5 % of net earned + net capital income above 15 150 €, at most 160 €; from age 18. -/
def yleLevy : Surcharge :=
  { rate := yleRate, exempt := yleThreshold, deduct := yleThreshold, round := Rule.unitHalfUp }

-- provenance: property (well-formedness of the parameter record)
theorem yleLevy_valid : TaxKernel.Surcharge.wf yleLevy = true := by decide

/-- 1341/1990 §3: "Korkotulo, josta on peritty ... lähdevero, ei ole ...
tuloverotuksessa veronalaista tuloa"; 484/2012 §2(1) uses income-tax net income.
Official texts fetched2026-11-27, hashes5a292f0546ae7505/4ffb7aff043ad904;
full URLs/hashes/scope: jobs/ownfi/X4e_conditions.md.
Both2025/2026 year policies call this base. Separate source-tax cash accounting
is outside this base correction. -/
def yleBase (p : Person) : Int :=
  -- 484/2012§2(1): "tai sitä korkeamman ... vahvistetun työtulon yhteismäärän".
  -- Existing confirmed full-year YEL input; source4ffb7aff043ad904 in X4e_conditions.md.
  max (netEarned p + pos (p.capital - p.yleExcludedInterest))
    (if p.yel then pos (p.yelWorkIncome.getD 0) else 0)

def yle (p : Person) : Int := if p.age < 18 then 0 else min yleMax (yleLevy.amount (yleBase p))

/-! ## Credits against several taxes -/

/-- The taxes a credit can be set against. -/
structure Taxes where
  state : Int
  municipal : Int
  medical : Int
  church : Int
  deriving Repr, Inhabited, DecidableEq

def Taxes.others (t : Taxes) : Int := t.municipal + t.medical + t.church
def Taxes.total (t : Taxes) : Int := t.state + t.others

/-- Deduct `l` from municipal tax, sairaanhoitomaksu and church tax "näiden verojen suhteessa" (TVL 125 § 1 mom,
133 §), never more than they hold; the cent left by rounding goes to the church tax, then nowhere. -/
def spread (t : Taxes) (l : Int) : Taxes :=
  let tot := t.others
  if tot ≤ 0 then t else
  let l := min (pos l) tot
  let dm := min t.municipal (divR .halfUp (l * t.municipal) tot)
  let dh := min t.medical (divR .halfUp (l * t.medical) tot)
  let dk := min t.church (pos (l - dm - dh))
  { t with municipal := t.municipal - dm, medical := t.medical - dh, church := t.church - dk }

/-- TVL 125 § 1 mom: the work income credit "valtiolle suoritettavasta tuloverosta"; the excess from the other
taxes in proportion. Not refundable: what the four taxes cannot absorb is lost. -/
def applyWorkCredit (t : Taxes) (w : Int) : Taxes :=
  let used := min (pos t.state) (pos w)
  spread { t with state := t.state - used } (pos w - used)

/-- TVL 132-133 §: the deficit credit; at most three quarters from the state earned-income tax alone, the rest from
state, municipal, sairaanhoitomaksu and church tax in proportion. Returns the taxes and the unused credit. -/
def applyDeficit (t : Taxes) (a : Int) : Taxes × Int :=
  let a := pos a
  let first := min (pos t.state) ((3 * a) / 4)
  let t1 := { t with state := t.state - first }
  let rest := a - first
  let tot := pos t1.total
  let r := min rest tot
  if tot = 0 then (t1, rest) else
  let ds := min t1.state (divR .halfUp (r * t1.state) tot)
  (spread { t1 with state := t1.state - ds } (r - ds), rest - r)

/-- Everything one person owes before the deficit credit. -/
structure Stage where
  netEarned : Int
  contributions : Int
  tyel : Int
  unemployment : Int
  daily : Int
  pensionDed : Int
  basicDed : Int
  taxable : Int
  stateBefore : Int
  pensionSurtax : Int
  workCredit : Int
  afterWork : Taxes
  capitalTax : Int
  yle : Int
  deriving Repr, Inhabited

def stage (r : Rates) (p : Person) : Stage :=
  let ti := taxableEarned p
  let s0 := stateTax ti + pensionSurtax p
  let t0 : Taxes := { state := s0, municipal := municipalTax r ti, medical := medical p ti,
                      church := if ti < municipalMinIncome then 0 else pctOf r.church ti }
  let w := workCredit p
  { netEarned := netEarned p, contributions := contributions p, tyel := tyel p, unemployment := unemployment p,
    daily := dailyAllowance p, pensionDed := pensionDed p, basicDed := basicDed (beforeBasic p), taxable := ti,
    stateBefore := s0, pensionSurtax := pensionSurtax p, workCredit := w, afterWork := applyWorkCredit t0 w,
    capitalTax := capitalTax p, yle := yle p }

/-- The deficit credit a person is entitled to (TVL 131 § 1 mom), before any spouse transfer: 30 % of the deficit,
at most 1 400 € + the child increase `inc`. Returns (credit, the uncapped 30 % share). -/
def deficitCredit (p : Person) (inc : Int) : Int × Int :=
  let share := pctOf deficitRate (pos (-p.capital))
  (min share (deficitMax + inc), share)

/-- The child increase of the deficit-credit maximum (131 § 1 mom), for `n` minor children. -/
def deficitChildInc (n : Nat) : Int := if n = 0 then 0 else if n = 1 then deficitChild1 else deficitChild2

/-- A person's final result. -/
structure Result where
  st : Stage
  final : Taxes
  capitalTax : Int
  deficitUsed : Int
  deficitLost : Int
  deriving Repr, Inhabited

/-- State income tax actually payable (earned + capital, after credits). -/
def Result.stateTotal (x : Result) : Int := x.final.state + x.capitalTax
def Result.employee (x : Result) : Int := x.st.contributions + x.final.medical
def Result.local (x : Result) : Int := x.final.municipal + x.final.church

end FiTax26
