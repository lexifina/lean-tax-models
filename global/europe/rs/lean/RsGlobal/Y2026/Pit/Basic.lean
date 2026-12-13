import RsGlobal.Y2026.Pit.Params
import RsGlobal.Y2026.Req59NewlySettled
import RsGlobal.Social
import TaxKernel.Keys
import TaxKernel.KeyRead

-- Copied from the vendored 1.x `RsTax/Basic.lean` by y2026/tools/pit_copy.py (namespace RsTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Serbia 2026: salary tax (schedular, monthly), capital income tax, employee contributions; the annual tax as a
function of the average annual salary

Salary tax: 12 equal monthly wages; each month 10 % of (wage − 34 221) (ЗПДГ чл. 15а, 16; Сл. гласник РС 109/2025),
not below 0. Employee contributions: 19,9 % (Закон о доприносима чл. 44).
* Maximum monthly base (чл. 41-42; 732 820 RSD in 2026, Сл. гласник РС 112/2025): applies unconditionally, including
  part-month and part-time work (чл. 41 ст. 3).
* Minimum monthly base (чл. 36-37, 39-40; 51 297 RSD in 2026, Сл. гласник РС 112/2025): pro-rated for part-month /
  disability reduced hours (чл. 39 ст. 1-3) and multi-employer part-time work (чл. 40 ст. 2-3); full minimum base for
  single-employer full-month work (чл. 36, чл. 40 ст. 1). The existing twelve-month single-employer wage
  calculation applies this minimum by default. `"rs_workingTimeBp"` supplies a proportional exception;
  separate employment months and employers are not represented.
-/

namespace RsTax26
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

/-! ## Y2026 (30 Nov 2026): новонастањени обвезник, ЗПДГ чл. 15в and Закон о доприносима чл. 15а

ЗПДГ чл. 15в ст. 1 (Сл. гласник РС 138/2022, in force 1.1.2026; global-law serbia zakon/2001/24-1 clan-015-03): the salary
tax base of a newly settled taxpayer employed indefinitely by a qualified employer "чини основица из члана 15а став 2.
овог закона умањена за 70%"; ст. 4: 1) not predominantly in Serbia in the 24 months before the contract, or 2) under 40
and abroad for study in the 12 months before; ст. 5: the job conditions are met for 1) when the monthly wage "већа од
439.692 динара", ст. 6: for 2) "већа од 293.128 динара"; ст. 8: five years from the contract. Закон о доприносима чл. 15а
ст. 1: the contribution base (employees and employers) "је зарада умањена за 70%" (minimum and maximum bases as for any
wage). Input (adult): `rs_newlySettled` (the conditions of ст. 1-4, 7-9 met), `rs_newlySettledCategory` 1 | 2 (ст. 4,
default 1); the ст. 5 / ст. 6 wage test is applied to each of the twelve months. -/
def adultRaw (c : HouseholdLine) (i : Nat) : Lean.Json := (TaxKernel.K.«adults».arr c.raw).toList.getD i Lean.Json.null

def newlySettledJ (j : Lean.Json) (w : Int) : Bool :=
  RsGlobal.Y2026.Req59NewlySettled.pitEligibleJ j Lean.Json.null w

def newlySettled (c : HouseholdLine) (i : Nat) (w : Int) : Bool :=
  RsGlobal.Y2026.Req59NewlySettled.pitEligible c i w

def newlySettledSsc (c : HouseholdLine) (i : Nat) (w : Int) : Bool :=
  RsGlobal.Y2026.Req59NewlySettled.sscEligible c i w

/-- 30 % of an amount (the 70 % reduction), half up. -/
def thirty (x : Int) : Int := RsGlobal.Y2026.Req59NewlySettled.thirty x

def salaryTaxNsWithPen (w pen : Int) : Int :=
  RsGlobal.Y2026.Req59NewlySettled.salaryTaxNsWithPen w pen

/-- The salary tax of adult `i` (чл. 15в when it applies). -/
def salaryTaxFor (c : HouseholdLine) (i : Nat) (w pen : Int) : Int :=
  if newlySettled c i w then salaryTaxNsWithPen w pen else salaryTaxWithPen w pen

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard salaryTaxNsWithPen 5300000 0 == 146676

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

/-- Y2026: employee contributions of adult `i` (Закон о доприносима чл. 15а: 30 % of the wage when чл. 15в applies). -/
def contribFor (floorBp? : Option Int) (c : HouseholdLine) (i : Nat) (w : Int) : Int :=
  if w ≤ 0 then 0 else
  if newlySettledSsc c i w then sumInts (months.map fun m => contribMonth floorBp? (thirty (monthOf w m)))
  else contrib floorBp? w

def belowFloor (w : Int) : Bool :=
  0 < w && months.any (fun m => monthOf w m < minMonthlyBase)

/-- ZPDG чл. 87-89: annual citizens' income tax for one person given `A` (average annual salary),
`earnedNet` (net wages + net book-keeping self-employment profit less 10 % PIT, eligible for under-40 3×A reduction),
`otherNet` (net rental income less 20 % tax, NOT eligible for under-40 reduction), `under40`, and `deps`. -/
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
    let salA := salaryTaxFor c i a.wages (penForAdult c i)
    let earnedNet := pos (a.wages - salA - contribFor floorBp? c i a.wages) + pos (pos a.selfEmployment - seTax)
    let otherNet := rentFor i
    (i, earnedNet, otherNet, decide (a.age < 40), annualForTax A earnedNet otherNet (decide (a.age < 40)))
  let depIdx : Nat := (perAdult.foldl (fun best row => if row.2.2.2.2 > best.2 then (row.1, row.2.2.2.2) else best) (0, 0)).1
  let deps : Int := c.nChildren
  sumInts (perAdult.map fun (i, en, on, u40, _) =>
    annualTaxSplit A en on u40 (if i == depIdx then deps else 0))

/-- 2026 self-employed SSC per adult (Закон о доприносима чл. 7-9, 12, 22(1)(2), 36-44, 52а(3), 66),
matching `RsGlobal.Social.selfFamily26` (`inclLoss := true`). Used to compute net family income under ЗФППСД чл. 30(1)(1). -/
def selfSscForAdult (floorBp? : Option Int) (a : Adult) : Int :=
  if a.selfEmployment == 0 then 0
  else
    let b := RsGlobal.Social.selfAnnualBase minMonthlyBase maxMonthlyBase floorBp? a.wages
      (if a.selfEmployment < 0 then 1 else a.selfEmployment)
    let rates : List Int :=
      if 0 < a.wages then [2400]
      else if 0 < a.pension then [2400, 75]
      else [2400, 1030, 75]
    sumInts (rates.map fun r => divR .halfUp (b * r) BP)

/-- 2026 means-tested child allowance (Дечији додатак, ЗФППСД чл. 2, 5, 26, 28, 30–33;
Решење од 19.01.2026, Уредба Сл. гласник РС 30/2026 од 27.03.2026 [примена од 01.04.2026], Решење од 20.07.2026).
Income test (чл. 30 ст. 1 т. 1): monthly net income per family member ≤ cenzus, evaluated exactly in para
(`netAnnual * 100 ≤ cenzusPara * 12 * members`).
Eligible children (чл. 26 ст. 1, 7): up to 4 children under age 19.
Single-parent family (чл. 28, 31, 33): `c.adults.length == 1 && !c.married` uses +20 % cenzus (чл. 31 ст. 2;
opt-in `"rs_singleParent30"` for +30 % under чл. 31 ст. 1) and +30 % monthly benefit (чл. 33 ст. 2). -/
def decijiDodatak26 (c : HouseholdLine) (netAnnual : Int) : Int :=
  let members : Int := (c.adults.length + c.children.length : Int)
  let eligibleCount : Int := min 4 ((c.children.filter (fun ch => ch.age < 19)).length : Int)
  if c.adults.isEmpty || eligibleCount ≤ 0 || members ≤ 0 then 0
  else
    let isSingle : Bool := c.adults.length == 1 && !c.married
    let isSp30 : Bool := isSingle && (c.bool? "rs_singleParent30" == some true)
    let subPeriod (monthsCount cenzBase cenz20 cenz30 amtBase amtSp30 : Int) : Int :=
      let cenz := if isSp30 then cenz30 else if isSingle then cenz20 else cenzBase
      let amt := if isSingle then amtSp30 else amtBase
      if netAnnual * 100 ≤ cenz * 12 * members then monthsCount * eligibleCount * amt else 0
    let totalPara :=
      subPeriod 3 ddCenzusJan26 ddCenzusSp20Jan26 ddCenzusSp30Jan26 ddAmountJan26 ddAmountSp30Jan26 +
      subPeriod 3 ddCenzusApr26 ddCenzusSp20Apr26 ddCenzusSp30Apr26 ddAmountApr26 ddAmountSp30Apr26 +
      subPeriod 6 ddCenzusJul26 ddCenzusSp20Jul26 ddCenzusSp30Jul26 ddAmountJul26 ddAmountSp30Jul26
    divR .halfUp totalPara 100

def out (c : HouseholdLine) : Out :=
  let ws := c.adults.map (·.wages)
  let floorBp? := workingTimeBp? c
  let sal := sumInts (c.adults.zipIdx.map fun (a, i) => salaryTaxFor c i a.wages (penForAdult c i))
  let soc := sumInts (c.adults.zipIdx.map fun (a, i) => contribFor floorBp? c i a.wages)
  let selfT := sumInts (c.adults.map fun a => divR .halfUp (pos a.selfEmployment * selfRate) BP)
  let capT := divR .halfUp ((pos c.interest + pos c.dividends + pos c.capitalGains) * capitalRate) BP
  let rentT := divR .halfUp (pos c.rentalIncome * (BP - rentCosts) * rentRate) (BP * BP)
  let annual := match c.int? "rs_avgAnnualSalary" with
    | some A => annualTotal A floorBp? c rentT
    | none => 0
  let selfSsc := sumInts (c.adults.map (selfSscForAdult floorBp?))
  let grossInc :=
    sumInts (c.adults.map fun a => pos a.wages + pos a.selfEmployment + pos a.pension) +
    pos c.interest + pos c.dividends + pos c.capitalGains + pos c.rentalIncome
  let netForDd := pos (grossInc - (sal + selfT + capT + rentT + annual + soc + selfSsc))
  let dd := decijiDodatak26 c netForDd
  let unsup :=
    (if (c.int? "rs_avgAnnualSalary").isNone then ["annual citizens' income tax (ZPDG art. 87-89): 2026 average annual salary not yet published by RZS (due Feb 2027); not computed (supply rs_avgAnnualSalary to compute it)"] else if annual > 0 then ["annual citizens' income tax (ZPDG art. 87-89): optional alternative-investment-fund credit (art. 89a) and SSC refund add-back (art. 87(6)) not modelled"] else []) ++
    (if floorBp?.isNone && ws.any belowFloor then ["monthly wage calculation uses twelve single-employer months and the minimum base (Zakon o doprinosima arts. 36, 40(1)); rs_workingTimeBp supplies the proportional base under arts. 39, 40(2)-(3); separate employment months and employers are not represented"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: taxed at 10 % on the amount given as taxable profit (art. 33, 38); lump-sum regime (paušalno, art. 40) not modelled (2300 self-employed SSC computed in global/2.0 Social)"] else []) ++
    (if c.interest != 0 then ["interest: taxed at 15 %; interest on dinar deposits and state bonds is exempt (art. 65): not distinguished"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pension: compulsory-insurance pensions are exempt (art. 9 (1) 17); others not modelled"] else []) ++
    (if c.pensionContributions > 0 && !(ws.any (· > 0)) then ["pensionContributions: ZPDG art. 21a(1)(2) salary-tax exemption (8 101/8 449 RSD/mo in 2025; 8 449/8 677 in 2026) applies only to contributions withheld from wages by an employer; no wage income present"] else []) ++
    (if !c.children.isEmpty then ["child benefits (ZFPPSD arts. 22-33): means-tested deciji dodatak modelled for up to 4 children under age 19 across 2026 sub-periods (single-parent +20 % cenzus default, rs_singleParent30 for +30 %, +30 % benefit); property/cadastral tests (arts. 29-30), school attendance and 13th payment (arts. 26(3), 33(4)), disability uplifts/age-26 extension (arts. 26(9), 33(2)-(3)), and parental allowance for newborns (roditeljski dodatak, arts. 22-24) not modelled"] else []) ++
    RsGlobal.Y2026.Req59NewlySettled.pitUnsupported c
  Out.make c "RS" "RSD" (sal + selfT + capT + rentT) (surtaxes := [("annualCitizensIncomeTax", annual)])
    (employeeSocial := soc) (benefits := dd)
    (detail := [Out.d "salaryTax" sal, Out.d "selfEmploymentTax" selfT, Out.d "capitalIncomeTax" capT, Out.d "rentTax" rentT,
                Out.d "decijiDodatak" dd,
                Out.d "taxableIncome" (sumInts (c.adults.zipIdx.map fun (a, i) =>
                  let penA := penForAdult c i
                  if newlySettled c i a.wages then RsGlobal.Y2026.Req59NewlySettled.salaryTaxableBaseNs a.wages penA
                  else
                    let penEx := if a.wages ≤ 0 || penA ≤ 0 then 0 else sumInts (months.map fun m => min (pensionCapMonth m) (monthOf penA m))
                    pos (a.wages - 12 * monthlyNonTaxable - penEx))),
                Out.dStr "note" "schedular: 10 % salary tax on pay less 34 221 a month; capital income 15 %; rent 20 % of 75 %; the annual tax is an overlay without credit"])
    (unsupported := unsup)

def country : Country :=
  { code := "RS", name := "Serbia (porez na zarade, porez na prihode od kapitala, doprinosi; godišnji porez)",
    currency := "RSD", year := "2025", compute := out }

-- 2026 employee SSC guards: чл. 36, 40(1) default monthly minimum; proportional exception and general ceiling retained.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard contrib none 10000 == 122508
#guard contrib none 360000 == 122508
#guard contrib (some BP) 360000 == 122508
#guard contrib (some 5000) 120000 == 61248
#guard contrib none 10000000 == 1749972
-- 2026 annual PIT formula guard (when rs_avgAnnualSalary supplied; under-40 excludes rental income)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualTotal 1813032 none { id := "a26", adults := [{ age := 35, wages := 0 }], rentalIncome := 10000000 } 1500000 == 28045

-- 2026 ZPDG art. 21a(2) voluntary pension salary-tax exemption guards (Jan 8 449, Feb-Dec 8 677; annual cap 103 896; SSC unchanged)
-- Wage 1 200 000 (100k/mo): without pen -> 12 * 6 578 = 78 936; with pen 120 000 (10k/mo >= cap) -> Jan (100000-34221-8449)*10%=5733, Feb-Dec 11*(100000-34221-8677)*10%=11*5710=62810 -> total 68 543
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard salaryTaxWithPen 1200000 0 == 78936
#guard salaryTaxWithPen 1200000 120000 == 68543
-- With pen 60 000 (5k/mo < cap) -> 12 * (100000-34221-5000)*10% = 12 * 6 078 = 72 936
#guard salaryTaxWithPen 1200000 60000 == 72936

-- 2026 ZFPPSD arts. 26, 28, 30–33 child allowance (dečiji dodatak) guards
-- 1a+3c @ 1 400 000 RSD: net 1 022 468, 21 301.42/mo/mem -> Apr-Jun & Jul-Dec single-parent (+20% cenzus, +30% amt) = 157 682
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "dd1", adults := [{ age := 35, wages := 1400000 }], children := [{ age := 5 }, { age := 8 }, { age := 12 }] }).benefits == 157682
#guard (out { id := "dd0", adults := [{ age := 35, wages := 1400000 }], children := [] }).benefits == 0
-- 2a married + 3c @ 1 400 000 RSD: net 1 022 468, 17 041.13/mo/mem -> Apr-Jun & Jul-Dec base cenzus & amt = 121 294
#guard (out { id := "dd2", adults := [{ age := 35, wages := 1400000 }, { age := 35, wages := 0 }], married := true, children := [{ age := 5 }, { age := 8 }, { age := 12 }] }).benefits == 121294
-- 1a+3c @ 300 000 RSD: net 177 492 -> all 3 sub-periods = 209 347
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "dd3", adults := [{ age := 35, wages := 300000 }], children := [{ age := 5 }, { age := 8 }, { age := 12 }] }).benefits == 209347
-- 1a+5c @ 300 000 RSD: capped at 4 children (ZFPPSD art. 26(7)) = 279 129
#guard (out { id := "dd4", adults := [{ age := 35, wages := 300000 }], children := [{ age := 2 }, { age := 4 }, { age := 6 }, { age := 8 }, { age := 10 }] }).benefits == 279129
-- 1a+3c @ 10 000 000 RSD: above cenzus -> 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "dd5", adults := [{ age := 35, wages := 10000000 }], children := [{ age := 5 }, { age := 8 }, { age := 12 }] }).benefits == 0
-- 1a+1c age 20 @ 300 000 RSD: outside age < 19 cutoff -> 0
#guard (out { id := "dd6", adults := [{ age := 45, wages := 300000 }], children := [{ age := 20 }] }).benefits == 0

end RsTax26

-- B5 statute tests: begin (dinars a month, 2026; expected values by arithmetic from the anchored bases and rates (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (Zakon o doprinosima za obavezno socijalno osiguranje čl. 37 / 38 with the 2026 notices: najniža mesečna osnovica 51.297 dinara, najviša 732.820 dinara, via anchors anchor_RsTax26_minMonthlyBase_2026, anchor_RsTax26_maxMonthlyBase_2026; čl. 44: employee PIO 14 %, health 5,15 %, unemployment 0,75 %, each rounded to the dinar): monthly pay 40 000 / 51 297 / 100 000 / 732 820 / 800 000
#guard RsTax26.contribBaseMonth none 40000 == 51297
#guard RsTax26.contribMonth none 40000 == 10209
#guard RsTax26.contribBaseMonth none 51297 == 51297
#guard RsTax26.contribMonth none 51297 == 10209
#guard RsTax26.contribBaseMonth none 100000 == 100000
#guard RsTax26.contribMonth none 100000 == 19900
#guard RsTax26.contribBaseMonth none 732820 == 732820
#guard RsTax26.contribMonth none 732820 == 145831
#guard RsTax26.contribBaseMonth none 800000 == 732820
#guard RsTax26.contribMonth none 800000 == 145831
-- B5 statute tests: end

-- B6 statute tests: begin (dinars, 2026 annual net family income; expected values by arithmetic from the anchored 2026 census and amounts (RsGlobal/Anchors.lean) and the quoted ЗФППСД articles; not the model's output)
/- Дечији додатак 2026 (ЗФППСД чл. 26, 30, 31, 33): Jan-Mar census 13 247,48 a member a month, amount 4 415,83 a child;
   Apr-Jun (Уредба Сл. гласник РС 30/2026) census 18 000,00, single parent +20 % 21 600,00 / +30 % 23 400,00, amount
   4 415,83, single parent +30 % 5 740,56; Jul-Dec census 18 468,00 (single parent 22 161,60 / 24 008,40), amount 4 530,64
   (single parent 5 889,83). Income test: net income / 12 / members <= census.
   Couple + 2 children (4 members): net 864 000 (18 000 a member a month): Apr-Jun and Jul-Dec:
     3 x 2 x 4 415,83 + 6 x 2 x 4 530,64 = 26 494,98 + 54 367,68 = 80 862,66 -> 80 863; net 864 001: Jul-Dec only, 54 368;
     net 886 464 (Jul census): 54 368; 886 465: 0.
   Single parent + 1 child (2 members): net 518 400 (21 600): 3 x 5 740,56 + 6 x 5 889,83 = 17 221,68 + 35 338,98 = 52 560,66
     -> 52 561; 518 401: 35 339; opting for +30 %: net 561 600 (23 400): 52 561; 561 601: 35 339. -/
-- provenance: statute (ЗФППСД чл. 30-31, 33 with Уредба Сл. гласник РС 30/2026 (from 1.4.2026), via anchors anchor_RsTax26_ddCenzusApr26 / _ddCenzusSp20Apr26 / _ddCenzusSp30Apr26 / _ddAmountApr26 / _ddAmountSp30Apr26)
#guard RsTax26.decijiDodatak26 { id := "r", year := 2026, married := true, adults := [{}, {}], children := [{ age := 5 }, { age := 10 }] } 864000 == 80863
#guard RsTax26.decijiDodatak26 { id := "r", year := 2026, married := true, adults := [{}, {}], children := [{ age := 5 }, { age := 10 }] } 864001 == 54368
#guard RsTax26.decijiDodatak26 { id := "r", year := 2026, married := true, adults := [{}, {}], children := [{ age := 5 }, { age := 10 }] } 886464 == 54368
#guard RsTax26.decijiDodatak26 { id := "r", year := 2026, married := true, adults := [{}, {}], children := [{ age := 5 }, { age := 10 }] } 886465 == 0
#guard RsTax26.decijiDodatak26 { id := "r", year := 2026, adults := [{}], children := [{ age := 5 }] } 518400 == 52561
#guard RsTax26.decijiDodatak26 { id := "r", year := 2026, adults := [{}], children := [{ age := 5 }] } 518401 == 35339
#guard RsTax26.decijiDodatak26 { id := "r", year := 2026, adults := [{}], children := [{ age := 5 }], raw := Lean.Json.mkObj [("rs_singleParent30", Lean.Json.bool true)] } 561600 == 52561
#guard RsTax26.decijiDodatak26 { id := "r", year := 2026, adults := [{}], children := [{ age := 5 }], raw := Lean.Json.mkObj [("rs_singleParent30", Lean.Json.bool true)] } 561601 == 35339
/- Monthly cap of the voluntary pension contribution withheld from pay that is not taxed (Закон о порезу на доходак
   грађана чл. 21а став 2, Сл. гласник РС 6/2026, 05 број 43-441/2026): 8 449 in January 2026 (notice of 2025), 8 677 from February 2026. -/
-- provenance: statute (ЗПДГ чл. 21а став 2 with Сл. гласник РС 6/2026, via anchor anchor_RsTax26_pensionExemptFebDec_2026)
#guard RsTax26.pensionCapMonth 1 == 8449
#guard RsTax26.pensionCapMonth 2 == 8677
#guard RsTax26.pensionCapMonth 12 == 8677
-- B6 statute tests: end
