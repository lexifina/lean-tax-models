import RoTax.Wage
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Romania 2025: the household (contract `cmp/shared/CONTRACT.md`)

Unit: the individual (no joint return in Romania). Wages: art. 78 monthly final tax (`Wage.lean`). Pensions: art. 100-101
monthly, CASS on the excess over 3.000 lei from August 2025 (art. 157^6). Investment income: final 10 % withholding on
interest and dividends (art. 97 alin. (1), (2), (7)), 1 % on long-held securities sold through a Romanian intermediary
(art. 97 alin. (8^1)), rents 10 % of 80 % (art. 84 alin. (3)), CASS on these in bands of 6/12/24 minimum wages (art.
170 alin. (2)-(4)). Independent activities (sistem real, art. 68): CAS on 12/24 minimum wages (art. 148), CASS on the
net income capped at 60 minimum wages and topped up to 6 (art. 170 alin. (1), art. 174 alin. (6)-(7)), tax 10 % of the
net income after CAS and CASS (art. 118 alin. (2) lit. b)). Child allowance: Legea nr. 61/1993.

Household mapping (stated choices):
* for two adults in 2025/26, `roInvestOwner` identifies `adult1`, `adult2` or `equal` ownership of the unassigned investment amounts.
  Without ownership facts, equal shares are illustrative; gain-sensitive individual CASS bands are marked unassessed;
* both parents count a minor they both maintain (art. 77; HG 1/2016 pct. 13(6)); from 2022 a child's `roMaintainedBy`
  (`adult1` or `adult2`) identifies a sole maintaining parent. A spouse is a dependant of the other when
  her or his own monthly income is within the applicable limit (2022: art. 77 alin. (3); later: alin. (5)).
  From 2022 an adult's `roClaimsSpouse: false` records that the spouse is not claimed;
* the 100 lei per child in education (art. 77 alin. (10) lit. b)) goes to the parent for whom it saves more tax (the
  law lets the parents choose, alin. (12)), unless a sole parent or `roSchoolClaimant` (`adult1`, `adult2`,
  or `none`) is given for that child; `roSchoolEnrolled` on a child gives actual enrolment.
  Without it `roSchoolMinAge` selects an age-only scenario, not a condition of entitlement;
* the contractual base salary equals the gross wage unless `"roBaseWage"` (monthly lei) is given: with
  `"roBaseWage": 4050` a wage of up to 4.300 lei a month receives the 300 lei of OUG nr. 156/2024;
* for the existing-contract branch of OUG 67/2022 art. 1(1)(a), an adult's `ro2022SalaryIncrease` records
  `fullTimeMainJob`, `voluntary`, `june1BaseWage`, `raisedBaseWage` and the qualifying `wholeMonths` at that base.
  For a full year on ordinary full-time pay, `monthlyGrossWages` optionally records all twelve gross payments in lei;
* under art. 1(1)(b), `ro2022NewHire` instead records `fullTimeMainJob`, `startsOnFirstDay`, `startMonth`,
  `baseWageThroughDecember` and twelve `monthlyGrossWages`; only a single uninterrupted contract is represented.
  `wholeMonths` identifies months with a full pay period; a contractual base alone does not establish that period;
* `"roDividendYear"`: 2024 (8 %), 2025 (default, 10 %) or 2026 (16 %), the year the dividend is distributed;
  `"roGains"`: `"long"` (default, 1 %), `"short"` (3 %) or `"foreign"` (10 % of the net gain, non-resident broker).
-/

namespace RoTax
open TaxKernel

structure Person where
  age : Nat := 40
  wages : Int := 0
  se : Int := 0
  pension : Int := 0
  interest : Int := 0
  dividends : Int := 0
  gains : Int := 0
  rent : Int := 0
  /-- 2 Dec 2026: net gains of disposal records, taxed by their own line; they count for the CASS base only -/
  cassGains : Int := 0
  increase2022 : Increase2022 := {}
  deriving Repr, Inhabited

def Person.monthlyIncome (p : Person) : Int :=
  (p.wages + p.se + p.pension + p.interest + p.dividends + p.gains + p.rent) / 12

structure Opts where
  divRate : Int := dividendRate2025
  gainRate : Int := gainRateLong
  baseWage : Option Int := none
  schoolMinAge : Nat := 3
  mw : Int := minWage2025
  /-- tax year (2022-2025): the wage law of each month (`lawFor`) and the child allowance -/
  year : Nat := 2025
  /-- `--eurostat` (convention, NOT statute): Eurostat earn_net ESMS 3.4, "Income tax and social security
  contributions parameters refer to the beginning of the fiscal year, i.e. changes occurring later during the year are
  ignored" (tests/data/_methodology/earn_net_esms.htm, sha256 89ab2734...): every month of wages under the law of
  January; pensions without the art. 157^6 CASS that starts in August 2025. The child allowance does not vary within
  ages 6-11 (2-18 band), so ESMS 3.4's "most generous" family-allowance rule changes nothing. -/
  es : Bool := false
  /-- `--euromod` (convention, NOT statute; round 15): EUROMOD's legislative parameters are those in force on 30 June
  of the policy year ("Legislative parameters of the tax system are referred in EM to 30 June": EUROMOD "Nowcasting
  prices" note, Feb 2025, sections 1.3-1.4, sha256 64eb954e350abd1c...; tests/convention_policy.json). The RO country
  report on file (Y16, 2022-2025) states no other treatment for these items. Every month of wages under the law of June
  (2023: 3.000 lei and 200 lei, the October 2023 minimum wage ignored; 2024: 3.300 lei and 200 lei, the July 2024
  minimum wage and 300 lei ignored); pensions without the art. 157^6 CASS that starts in August 2025. -/
  em : Bool := false
  deriving Repr, Inhabited

structure PersonOut where
  wage : WageYear := {}
  pensionCass : Int := 0
  pensionTax : Int := 0
  invTax : Int := 0
  rentTax : Int := 0
  invCassIncome : Int := 0
  invCass : Int := 0
  pfaCas : Int := 0
  pfaCass : Int := 0
  pfaTax : Int := 0
  deriving Repr, Inhabited

def PersonOut.tax (o : PersonOut) : Int := o.wage.tax + o.pensionTax + o.invTax + o.rentTax + o.pfaTax
def PersonOut.social (o : PersonOut) : Int :=
  o.wage.cas + o.wage.cass + o.pensionCass + o.invCass + o.pfaCas + o.pfaCass

/-- art. 170 alin. (3): CASS base for income from art. 155 lit. c)-h): 0, 6, 12 or 24 minimum wages. -/
def invCassBase (mw inc : Int) : Int :=
  if 24 * mw ≤ inc then 24 * mw else if 12 * mw ≤ inc then 12 * mw else if 6 * mw ≤ inc then 6 * mw else 0

/-- art. 148 alin. (2): CAS base for independent activities. -/
def pfaCasBase (mw se : Int) : Int :=
  if casPfaHigh * mw ≤ se then casPfaHigh * mw else if casPfaLow * mw ≤ se then casPfaLow * mw else 0

/-- Investment income and rents of one person: (tax, rent tax, CASS income, CASS). -/
def investment (o : Opts) (p : Person) : Int × Int × Int × Int :=
  let tI := pctIncomeYear o.year interestRate (pos p.interest)
  let tD := pctIncomeYear o.year o.divRate (pos p.dividends)
  let tG := pctIncomeYear o.year o.gainRate (pos p.gains)
  let rentNet := pos p.rent - pctOf rentForfeit (pos p.rent)
  let tR := pctIncomeYear o.year taxRate rentNet
  -- art. 170 alin. (4) lit. c), d): interest and dividends "diminuate cu impozitul reținut"
  -- 2 Dec 2026: art. 155 alin. (1) lit. d) with art. 170 alin. (4): the gain on a transfer of securities stated as a
  -- disposal record is investment income for the contribution bands like the aggregate `capitalGains`.
  let inc := (pos p.interest - tI) + (pos p.dividends - tD) + pos p.gains + pos p.cassGains + rentNet
  (tI + tD + tG, tR, inc, pctOf cassRate (invCassBase o.mw inc))

/-- Independent activities in sistem real, net income `se`: (CAS, CASS, tax). `exemptTopUp`: art. 174 alin. (7). -/
def pfa (mw se : Int) (exemptTopUp : Bool) (cap : Int := cassPfaCap) (year : Nat := 2025) : Int × Int × Int :=
  if se ≤ 0 then (0, 0, 0) else
  let cas := pctOf casRate (pfaCasBase mw se)
  let cassOwn := pctOf cassRate (min se (cap * mw))
  let topUp := if exemptTopUp then 0 else pos (pctOf cassRate (cassPfaFloor * mw) - cassOwn)
  -- art. 118 alin. (2) lit. b) and (2^4): CAS and CASS (not the top-up) deducted, at most the net income
  let taxable := pos (se - min se (cas + cassOwn))
  (cas, cassOwn + topUp, pctIncomeYear year taxRate taxable)

/-- Everything for one person; `deps`, `young`, `school` feed the wage deduction. -/
def personCalc (o : Opts) (p : Person) (deps : Nat) (school : Nat → Nat)
    (depsOf : Nat → Nat := fun _ => deps) : PersonOut :=
  let baseOf : Int → Int := fun g => o.baseWage.getD g
  let law : Nat → MonthLaw := lawFor o.year
  let w := wageYear (if o.es then (fun _ => law 1) else if o.em then (fun _ => law 6) else law) p.wages baseOf deps
    (decide (p.age < youngAge))
    (school 1) depsOf p.increase2022 school
  -- Law 141/2025 VII(3): pension CASS applies "între 1 august 2025 și 31 decembrie 2027".
  -- Fiscal Code 157^6: "3.000 lei, pentru fiecare drept de pensie"; 100(1) deducts CASS.
  -- Official held 2026 text and SHA256: Params.cassPfaCapForYear; ordinary monthly pension.
  let (pc, pt) := pensionYear p.pension
    (if o.year == 2026 then 1 else if o.es || o.em then 13 else pensionCassFirstMonth) o.year
  let (it, rt, ci, cc) := investment o p
  let exempt := decide (cassPfaFloor * o.mw ≤ p.wages) || decide (cassPfaFloor * o.mw ≤ invCassBase o.mw ci)
    || decide (0 < p.pension)
  let (fc, fs, ft) := pfa o.mw p.se exempt (cassPfaCapForYear o.year) o.year
  { wage := w, pensionCass := pc, pensionTax := pt, invTax := it, rentTax := rt, invCassIncome := ci,
    invCass := cc, pfaCas := fc, pfaCass := fs, pfaTax := ft }

/-- Legea nr. 61/1993 art. 3: allowance for one child for a year. -/
def childAllowance (age : Nat) : Int :=
  if age < 2 then 12 * allowanceUnder2 else if age < minorAge then 12 * allowance2to18 else 0

/-- The same for tax year `y` (`allowanceUnder2Y`, `allowance2to18Y`). -/
def childAllowanceY (y age : Nat) : Int :=
  if y ≥ 2025 then childAllowance age else
  if age < 2 then 12 * allowanceUnder2Y y else if age < minorAge then 12 * allowance2to18Y y else 0

/- Legea 61/1993 art. 3 amounts 719 / 292 lei a month (2025; EUROMOD Country Report Romania, Table 2.4; not an official
   text; the 2026 amount is not read): age 1: 12 x 719 = 8 628; age 5: 12 x 292 = 3 504; age 18: 0. -/
-- provenance: independent (EUROMOD Country Report Romania 2022-2025, Table 2.4, p. 37)
#guard [childAllowanceY 2026 1, childAllowanceY 2026 5, childAllowanceY 2026 18] == [8628, 3504, 0]

def optsOf (c : HouseholdLine) : Opts :=
  { divRate := (match c.int? "roDividendYear" with
      | some 2024 => dividendRate2024
      | some 2026 => dividendRate2026
      | some y => dividendRateForYear y.toNat
      | none => dividendRateForYear c.year),
    gainRate := gainRateForYear c.year ((c.str? "roGains").getD "long"),
    baseWage := c.int? "roBaseWage",
    -- Law 198/2023 art. 248(3): "Grupa mică ... devine obligatorie ... 2030-2031".
    -- Order 4018/2024 annex 1 art. 6(1): "copiilor de 4 ani în grupa mijlocie".
    schoolMinAge := ((c.int? "roSchoolMinAge").getD (if 2024 ≤ c.year && c.year ≤ 2026 then 4 else 3)).toNat,
    year := c.year,
    mw := if c.year ≥ 2025 then minWage2025 else (lawFor c.year 1).mw }

private def grossPayments (supplied : Lean.Json) : Option (List Int) :=
  supplied.getArr?.toOption.bind fun values => values.toList.mapM (fun value => value.getInt?.toOption)

/-- OUG 67/2022 art. 1(1)(b),(2)–(4): a new full-time main job at a contractual 2,750 lei, excluding additions. -/
private def declaredNewHire2022 (fact : Lean.Json) (annual : Int) : Increase2022 := Id.run do
  let some start := (fact.getObjValAs? Nat "startMonth").toOption | return {}
  let some gross := (fact.getObjVal? TaxKernel.K.«monthlyGrossWages».name).toOption.bind grossPayments | return {}
  if !(TaxKernel.K.«fullTimeMainJob».bool fact false && TaxKernel.K.«startsOnFirstDay».bool fact false &&
      (fact.getObjValAs? Int "baseWageThroughDecember").toOption == some increasedBase2022 &&
      6 ≤ start && start ≤ 12 && gross.length == 12 && gross.sum == annual) then return {}
  if !((gross.take (start - 1)).all (· == 0) && (gross.drop (start - 1)).all (increasedBase2022 ≤ ·)) then return {}
  -- OUG 67/2022 art. 1(4)(c): "fracţia din lună pentru care se determină veniturile din salarii".
  let paidMonths := (fact.getObjVal? TaxKernel.K.«wholeMonths».name).toOption.bind fun supplied =>
    supplied.getArr?.toOption.bind fun values => values.toList.mapM (fun value => value.getNat?.toOption)
  let wholeMonths := match paidMonths with
    | some declared => if declared.all (fun month => start ≤ month && month ≤ 12) && declared.eraseDups == declared then declared else []
    | none => []
  return { wholeMonths, payroll := some gross, newHireMonth := some start }

/-- OUG 67/2022 art. 1(1)(a)–(b),(2)–(4), HG 1071/2021 art. 1: the two contract histories are alternatives. -/
private def declaredIncrease2022 (adult : Lean.Json) (annual : Int) : Increase2022 :=
  let existing := (adult.getObjVal? TaxKernel.K.«ro2022SalaryIncrease».name).toOption
  let fact := existing.getD .null
  if let some hire := (adult.getObjVal? TaxKernel.K.«ro2022NewHire».name).toOption then
    if existing.isSome then {} else declaredNewHire2022 hire annual
  else if TaxKernel.K.«fullTimeMainJob».bool fact false && TaxKernel.K.«voluntary».bool fact false &&
      (fact.getObjValAs? Int "june1BaseWage").toOption == some juneBase2022 &&
      (fact.getObjValAs? Int "raisedBaseWage").toOption == some increasedBase2022 then
    let wholeMonths := ((TaxKernel.K.«wholeMonths».arr fact).toList.filterMap (fun value => value.getNat?.toOption)).filter
      (fun month => 6 ≤ month && month ≤ 12)
    if wholeMonths.isEmpty then {} else
    match (fact.getObjVal? TaxKernel.K.«monthlyGrossWages».name).toOption with
    | none => { wholeMonths }
    | some supplied =>
      match grossPayments supplied with
      | some gross =>
        if gross.length == 12 && gross.sum == annual && gross.all (fun month => juneBase2022 ≤ month) &&
            wholeMonths.all (fun month => increasedBase2022 ≤ gross[month - 1]?.getD 0) then
          { wholeMonths, payroll := some gross }
        else {}
      | none => {}
  else {}

private def householdPersons (c : HouseholdLine) : List Person :=
  let owner := c.str? "roInvestOwner"
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int :=
    if n ≤ 1 || owner == some "adult1" then (if i == 0 then x else 0)
    else if n == 2 && (c.year == 2025 || c.year == 2026) && owner == some "adult2" then (if i == 1 then x else 0)
    else (if i == 0 then half1 x else half2 x)
  -- Art. 170(2)–(4)(d): attribute named paid dividends to the recipient; share only the unassigned remainder.
  let assigned := ((c.raw.getObjValAs? (List Nat) "roPaidDividendsByAdult").toOption.getD []).map Int.ofNat
  let named := if n == 2 && (c.year == 2025 || c.year == 2026) && assigned.length == n &&
      assigned.sum ≤ c.dividends then assigned else []
  let dividendsOf (index : Nat) := (named[index]?.getD 0) + share (c.dividends - named.sum) index
  let rawAdults := TaxKernel.K.«adults».arr c.raw
  (c.adults.zip (List.range n)).map fun (a, i) =>
    { age := a.age, wages := a.wages, se := a.selfEmployment, pension := a.pension,
      interest := share c.interest i, dividends := dividendsOf i, gains := share c.capitalGains i,
      cassGains := (((c.raw.getObjValAs? (List Int) "roDisposalGainsByAdult").toOption.getD [])[i]?).getD 0,
      rent := share c.rentalIncome i, increase2022 := if c.year == 2022 then
        declaredIncrease2022 (rawAdults[i]?.getD .null) a.wages else {} }

/-- Arts. 156, 170(2)–(4)(d): the contribution bands apply separately to each individual.
Compare zero and full ownership holding each person's other receipts fixed; the bands are monotone. -/
def gainOwnershipWarning (c : HouseholdLine) : List String :=
  if (c.year != 2025 && c.year != 2026) || c.adults.length != 2 || c.capitalGains ≤ 0 ||
      ["adult1", "adult2", "equal"].contains ((c.str? "roInvestOwner").getD "") then [] else
  let opts := optsOf c
  let sensitive := (householdPersons c).any fun person =>
    let receipts := (investment opts { person with gains := 0 }).2.2.1
    invCassBase opts.mw receipts != invCassBase opts.mw (receipts + c.capitalGains)
  if sensitive then ["2100 investment CASS grade C: gain ownership unassessed; the equal-share figure is illustrative. Supply roInvestOwner (adult1, adult2 or equal) for the unassigned investments (Cod fiscal art. 170)."] else []

def outWith (args : List String) (c : HouseholdLine) : Out :=
  let o := { optsOf c with es := args.contains "--eurostat", em := args.contains "--euromod" }
  let n := c.adults.length
  let rawAdults := TaxKernel.K.«adults».arr c.raw
  let persons := householdPersons c
  let minors := c.childrenUnder minorAge
  -- Codul fiscal art. 77(10)(b): "dacă acesta este înscris într-o unitate de învățământ".
  let rawChildren := TaxKernel.K.«children».arr c.raw
  let children := c.children.zip rawChildren.toList
  let childField (raw : Lean.Json) (key : String) : String :=
    if c.year ≥ 2022 then (raw.getObjValAs? String key).toOption.getD "" else ""
  let parentIdx (name : String) : Option Nat :=
    if name == "adult1" && n ≥ 1 then some 0 else if name == "adult2" && n ≥ 2 then some 1 else none
  let soleParent (raw : Lean.Json) : Option Nat :=
    parentIdx (childField raw "roMaintainedBy")
  -- Art. 77(6): "fiecărui contribuabil în întreținerea căruia/cărora se află aceștia".
  -- For 2022, HG 1/2016 pct. 13(6): "se acordă fiecăruia dintre părinţi, respectiv tutorelui".
  let minorsOf (i : Nat) := (children.filter fun (child, raw) =>
    child.age < minorAge && (soleParent raw).getD i == i).length
  -- Art. 77(10)(b), from 2023: "părintelui care realizează venituri din salarii".
  let salaried (i : Nat) : Bool := (persons[i]?).any fun person => decide (0 < person.wages)
  -- Art. 77(12): "se acordă unuia dintre părinți ... a unei declarații ... din partea părintelui beneficiar".
  -- OM 3800/2023 art. 1(1), OM 4319/2023 annex 1 arts. 4–5: the new intake starts on 1 September, not 1 January.
  let schoolAge (month : Nat) :=
    if c.year == 2023 && (c.int? "roSchoolMinAge").isNone && !o.es && !o.em && 9 ≤ month then 4 else o.schoolMinAge
  let schoolOf (fallback i month : Nat) := if c.year < 2023 || !(salaried i) then 0 else (children.filter fun (child, raw) =>
    let name := childField raw "roSchoolClaimant"
    let parent := soleParent raw
    child.age < minorAge && TaxKernel.K.«roSchoolEnrolled».bool raw (decide (schoolAge month ≤ child.age)) &&
      name != "none" && parent.getD i == i && (parentIdx name).getD (parent.getD fallback) == i).length
  -- dependants of person i: the minor children plus a low-income spouse (art. 77 alin. (5)-(7))
  -- HG 1/2016, titlul IV pct. 13(10)(c): "acordul persoanei întreţinute".
  let claimsSpouse (i : Nat) := c.year < 2022 || TaxKernel.K.«roClaimsSpouse».bool (rawAdults[i]?.getD .null) true
  -- HG 1/2016 titlul IV pct. 13(8)(a), as amended by HG 354/2018: "începând cu luna următoare".
  let eligibleSpouse (other : Person) (mw : Int) (index month : Nat) := Id.run do
    if let some start := other.increase2022.newHireMonth then
      if month > start || ({ other with wages := 0 } : Person).monthlyIncome > dependantLimit2022 then return false
      if month < start then return true
      let some claimant := persons[index]? | return false
      let prior := month - 1
      let previousGross := (claimant.increase2022.payroll.getD (months claimant.wages))[prior - 1]?.getD 0
      let previous := wageMonth2022 (lawFor 2022 prior)
        { gross := previousGross, baseWage := previousGross, deps := minorsOf index + 1, young := false,
          schoolKids := 0, documentedIncrease2022 := claimant.increase2022.wholeMonths.contains prior }
      return previous.ded > 0
    return other.monthlyIncome ≤ (if o.year ≤ 2022 then dependantLimit2022 else pctOf dependantPct mw)
  let depsAt (mw : Int) (month i : Nat) : Nat :=
    let spouseDep : Bool := (match persons[1 - i]? with
      | some q => n == 2 && c.married && decide (i < 2) && claimsSpouse i &&
          eligibleSpouse q mw i month
      | none => false)
    minorsOf i + cond spouseDep (1 : Nat) 0
  let depsOf := depsAt o.mw 1
  -- Art. 77(3), (5) from 2023: "în vigoare în luna de realizare a venitului", "nu depăşesc lunar 20%".
  -- Annual social contribution bases still use the January minimum in optsOf.
  let monthlyDeps (i m : Nat) : Nat :=
    if 2023 ≤ o.year && o.year ≤ 2026 then
      depsAt (lawFor o.year (if o.es then 1 else if o.em then 6 else m)).mw m i
    else if o.year == 2022 then depsAt o.mw m i
    else depsOf i
  let runAll (schoolTo : Nat) : List PersonOut :=
    (persons.zip (List.range n)).map fun (p, i) => personCalc o p (depsOf i) (schoolOf schoolTo i) (monthlyDeps i)
  let optA := runAll 0
  let optB := runAll 1
  let totTax (l : List PersonOut) := sumInts (l.map PersonOut.tax)
  let (res, schoolTo) := if n == 2 && (totTax optB < totTax optA ||
    (c.year ≥ 2023 && !(salaried 0) && salaried 1)) then (optB, 1) else (optA, 0)
  let firstSchool := schoolOf schoolTo 0 1
  let secondSchool := schoolOf schoolTo 1 1
  let tax := totTax res
  let social := sumInts (res.map PersonOut.social)
  let ben := sumInts (c.children.map fun k => childAllowanceY o.year k.age)
  let get (f : PersonOut → Int) : Int := sumInts (res.map f)
  Out.make c "RO" "RON" tax (employeeSocial := social) (benefits := ben)
    (detail := [Out.d "wageTax" (get fun r => r.wage.tax), Out.d "wageCAS" (get fun r => r.wage.cas),
      Out.d "wageCASS" (get fun r => r.wage.cass), Out.d "personalDeduction" (get fun r => r.wage.ded),
      Out.d "untaxed300" (get fun r => r.wage.untaxed),
      Out.d "pensionTax" (get PersonOut.pensionTax), Out.d "pensionCASS" (get PersonOut.pensionCass),
      Out.d "investmentTax" (get PersonOut.invTax), Out.d "rentTax" (get PersonOut.rentTax),
      Out.d "investmentCASS" (get PersonOut.invCass), Out.d "pfaCAS" (get PersonOut.pfaCas),
      Out.d "pfaCASS" (get PersonOut.pfaCass), Out.d "pfaTax" (get PersonOut.pfaTax),
      Out.d "dependantsAdult1" (depsOf 0), Out.d "schoolChildrenAdult1" firstSchool,
      Out.d "schoolChildrenAdult2" secondSchool,
      Out.d "schoolChildrenTo" (if secondSchool == 0 then 0 else if firstSchool == 0 then 1 else -1),
      Out.d "taxableIncome" (get fun r => r.wage.base),
      Out.dStr "note" "monthly final wage tax (art. 78), each month under its own law (lawFor year month)"])
    (unsupported := gainOwnershipWarning c ++ ["employer CAM 2.25 % and the employer's part-time CAS/CASS top-up (art. 146 alin. (5^9))",
      "disability (art. 60 pct. 1) and R&D (art. 60 pct. 3) exemptions",
      "meal tickets, holiday vouchers, benefits in kind",
      "voluntary pension/health deductions (art. 78 alin. (2) lit. a) (iii)-(v))",
      "income norms (art. 69), IP income (art. 72-73), second jobs (art. 78 alin. (2) lit. b))",
      "child allowance for disabled children and pupils over 18"] ++
      (if c.year == 2022 && c.adults.any (fun a => a.wages > 0) then ["OUG 67/2022 art. 1: the existing-contract and new-hire facts are alternatives. A new hire on the first day of June–December requires zero prior wages, a full-time main job at a contractual 2,750 through December, and twelve reconciled gross payments. Only declared wholeMonths receive the full exclusion; missing or invalid full-month evidence leaves the pay schedule intact. An existing contract may optionally supply its full-year payroll. Partial-month amounts, other jobs and interruptions are not represented."] else []) ++
      (if c.year ≥ 2023 && minors > 0 then ["Art. 77(6), (10)(b), (12): absent child-specific facts, both parents are treated as maintaining the child, enrolment is an age scenario, and the school claim is assigned where it reduces tax most. The school-child counts report January. The ordinary 2023 age scenario uses four from September; actual enrolment or an explicit age overrides it. Family facts are otherwise held constant."] else []) ++
      (if c.year ≥ 2022 && c.married then ["Art. 77 and HG 1/2016 pct. 13: an income-eligible spouse is assumed claimed unless roClaimsSpouse is false on the claiming adult. No filing documents are checked. dependantsAdult1 reports January; payroll uses the applicable month's eligibility."] else []) ++
      (if c.year == 2026 && c.adults.any (fun a => a.wages > 0) then ["2026 ordinary wages: annual income spread over twelve full months at the main job; contractual base defaults to each monthly gross unless roBaseWage is supplied. OUG89/2025 III relief assumes full-time employment/service, no contractual salary reduction, and no meal/vacation/food extras in the ceiling. Partial-month relief, hours, salary history and other job categories are not represented. The dependant count in detail is the January count; the calculation uses each month's minimum."] else []) ++
      (if c.year < 2025 then ["tax year " ++ toString c.year ++ ": wages (minimum wage, non-taxable sum, art. 77 deduction), CAS/CASS and the child allowance are year-specific; pensions (art. 100 allowance, no CASS before August 2025), investment and rental CASS bands (with that year's January minimum wage) and PFA rules are the 2025 ones; dividends: 8 % in 2023-2024 (art. 97 alin. (7), OG nr. 16/2022), the 2022 rate is not cited and the 2025 rate is used" ] else []) ++
      (if c.year < 2022 then ["tax year before 2022: computed with the 2022 law"] else []) ++
      (if o.es then ["--eurostat: Eurostat earn_net ESMS 3.4 convention, not statute (January's wage law all year; no pension CASS before the year's start rule)"] else []) ++
      (if o.em then ["--euromod: EUROMOD 30 June convention, not statute (June's wage law all year; no pension CASS from August 2025)"] else []))

def out (c : HouseholdLine) : Out := outWith [] c

def country : Country :=
  { code := "RO", name := "Romania", currency := "RON", year := "2025", compute := out, computeWith := outWith }

end RoTax

-- B5 statute tests: begin (lei; expected values by arithmetic from the anchored amounts (Anchors.lean) and the quoted Codul fiscal provisions; not the model's output)
-- provenance: statute (Codul fiscal art. 148 alin. (1)-(2): CAS for independent activities due when net income reaches 12 minimum wages; base 12 minimum wages for income in [12, 24) and 24 minimum wages from 24, via anchors anchor_RoTax_casPfaBands_2025, anchor_RoTax_casPfaHigh_2025): minimum wage 4 050 lei, net income 48 599 / 48 600 / 97 199 / 97 200 / 1 000 000 lei
#guard RoTax.pfaCasBase 4050 48599 == 0
#guard RoTax.pfaCasBase 4050 48600 == 48600
#guard RoTax.pfaCasBase 4050 97199 == 48600
#guard RoTax.pfaCasBase 4050 97200 == 97200
#guard RoTax.pfaCasBase 4050 1000000 == 97200
-- provenance: statute (Codul fiscal art. 100 alin. (1): "suma neimpozabile lunare de 3.000 lei", via anchor anchor_RoTax_pensionAllow; art. 156 CASS 10 % on the part above 3 000 lei from the first month of the new rule (Legea 141/2025), via anchor anchor_RoTax_pensionCassFirstMonth_2025; art. 101 tax 10 % after the CASS, via anchor anchor_RoTax_taxRate): monthly pension 3 000 / 5 000 lei before and from the first CASS month
#guard RoTax.pensionMonth 9 3000 8 2026 == (0, 0)
#guard RoTax.pensionMonth 7 5000 8 2026 == (0, 200)
#guard RoTax.pensionMonth 8 5000 8 2026 == (200, 180)
#guard RoTax.pensionMonth 12 13000 8 2026 == (1000, 900)
-- provenance: statute (Legea 61/1993 art. 3 alin. (1): alocația de stat 719 lei under 2 and 292 lei from 2 to 18 (indexation suspended for 2025), "până la vârsta de 18 ani", via anchor anchor_RoTax_minorAge): a year at ages 1 / 2 / 17 / 18
#guard RoTax.childAllowance 1 == 8628
#guard RoTax.childAllowance 2 == 3504
#guard RoTax.childAllowance 17 == 3504
#guard RoTax.childAllowance 18 == 0
-- B5 statute tests: end

-- B7 statute tests: begin (lei, 2026; expected values by arithmetic from the Codul fiscal amounts (RoTax/Anchors.lean, the 2026 cap of art. 170 (1) as amended by Legea 239/2025); not the model's output)
/- Codul fiscal art. 170 (1) (Legea 239/2025, from the income of 2026): the CASS base of independent activities is the net
   income, at least 6 and at most 72 gross minimum wages; art. 156: 10 %. With a minimum wage of 4 050 lei:
   floor 6 x 4 050 = 24 300 (CASS 2 430), cap 72 x 4 050 = 291 600 (CASS 29 160).
   Net income 10 000: 2 430; 100 000: 10 000; 400 000: 29 160. The 2025 cap (60 minimum wages) is not used for 2026. -/
-- provenance: statute (Codul fiscal art. 170 (1), art. 156, via anchors anchor_RoTax_cassPfaCap_2025 / anchor_RoTax_cassPfaFloor_2025)
#guard RoTax.cassPfaCapForYear 2026 == 72
#guard [10000, 100000, 400000].map (fun se => (RoTax.pfa 4050 se false (RoTax.cassPfaCapForYear 2026) 2026).2.1) == [2430, 10000, 29160]
-- B7 statute tests: end
