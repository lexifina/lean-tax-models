import UsGlobal.UsState
import UsGlobal.StatePitUsb2c
import TaxKernel.Keys
import TaxKernel.KeyRead
import UsGlobal.ChargeIds

/-!
# United States: the 2026 state income tax parameter engine (30 Nov 2026)

`engineCharges p g` computes one state's 2026 resident income tax from a `StateParams` record (schema in
`uscov/stateparams/SCHEMA.md`; records are generated into `UsGlobal/StateParams26.lean` by `gen.py`).
Order of the steps, each in whole dollars:

1. filing status: married = `mfj`; one adult with a child under 19 = `hoh`; else `single`.
2. start: federal AGI, federal taxable income, or gross income (wages, business, pensions, interest, dividends,
   gains, rent; no Social Security), plus the additions, less the exclusions (Social Security, pension, capital gain
   percentage, U.S. obligation interest).
3. standard deduction (amounts, the federal one, or none; skipped when the start is federal taxable income), or the
   household's `itemizedDeductions` when larger and allowed; exemptions as a deduction (after the standard one).
4. brackets (marginal, basis points) or the flat rate, rounded half up to the dollar.
5. exemption credits, then the credits in the listed order: non-refundable ones at most the tax left, refundable ones
   in full.

Household keys read: `usBondInterest`/`usTreasuryInterest`, `otherStateMuniInterest`/`municipalBondInterestOutOfState`,
`itemizedDeductions`, adults' `blind`, `retirementIncome`.
Engine reading of the schema where it is silent: `per_person` credits count the filer(s) only (taxpayer and spouse);
`per_dependent` counts every child; an exemption phase-out takes `per` dollars off the exemption total for each
`step` dollars, or part of one, of state AGI above `start` (single/hoh/mfs use the single start); `table` credits take
the first row whose bound is at least state AGI (`mfj` column for married, else the `single` one); `marriage =
"mfj_double_single"` taxes half the taxable income on the single schedule and doubles it; `separate_combined` splits
the base between the spouses in proportion to their own earnings, gives each the `mfs` (else `single`) standard
deduction and schedule, and the dependents' exemptions to the higher earner (personal ones to each).
-/

namespace UsGlobal.StateEngine26
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean
open UsGlobal.StatePitB (arr hr)
open UsGlobal.StatePitB2 (zeroKeys)
open UsGlobal.StatePitB3 (adultBool)

/-- L057 (reviewer D9 2026-12-12): how a state credit is computed (was a String naming the rule; the tables name only these,
so the type is closed: a misspelt rule no longer compiles, where it used to give no credit). -/
inductive CreditKind26 where
  | perDependent | perPerson | pctFederalEitc | pctEitc2020 | pctLowerEarner | pctFederalCdcc | flat | table
  deriving Repr, DecidableEq, Inhabited, BEq

structure Credit26 where
  name : String
  kind : CreditKind26
  amount : Int := 0
  pctBp : Int := 0
  refundable : Bool := false
  rows : List (Int × Int × Int) := []   -- table: (state AGI up to, single amount, mfj amount)
  cap : Int := 0                    -- pct_federal_eitc: the credit is at most this (0 = no limit)
  plusIfChildren : Int := 0         -- pct_federal_eitc: added when the credit is positive and a child under 19 lives in the household
  fedLimited : Bool := false        -- pct_federal_cdcc: base is the federal credit as allowed after the IRC 26(a) tax limit
  pctRows : List (Int × Int) := []  -- pct_federal_cdcc: (state income below, rate bp) bands; above the last band 0; replaces pctBp when set
  pctByKids : List Int := []        -- pct_federal_eitc: rate (bp) for 1, 2, 3, ... children (last entry for more); none = 0 without children; replaces pctBp when set
  -- model review, 2 Dec 2026 (US-01):
  pctNoKids : Int := 0              -- pct_federal_eitc without pctByKids: rate (bp) for a filer without children (0 = pctBp), e.g. 36 M.R.S. 5219-S (1-A)
  ageUnder : Nat := 0               -- per_dependent: only children under this age count (0 = all)
  maxKids : Int := 0                -- per_dependent: at most this many children (0 = no limit)
  youngUnder : Nat := 0             -- per_dependent: children under this age get youngAmount instead of amount (0 = none)
  youngAmount : Int := 0
  -- per_dependent: the credit loses phPer for each phStep (or fraction) of state AGI above the start (phPer 0 = none)
  phStartSingle : Int := 0
  phStartMfj : Int := 0
  phStartHoh : Int := 0
  phPer : Int := 0
  phStep : Int := 0
  prorateAgi : Bool := false        -- pct_eitc_2020: the credit is multiplied by state AGI / federal AGI (at most 1)
  -- model review, 2 Dec 2026 (US-01, Colorado child tax credit): a `table` credit with `ageUnder` > 0 is the row amount for
  -- each child under that age; `tableOnFedAgi`: the row is found by federal AGI, not state AGI
  tableOnFedAgi : Bool := false
  deriving Inhabited

/-- The figure a state's income tax starts from. L058 (reviewer D4 2026-12-12): was a String compared with literals, and a
value outside the list (the Virgin Islands table had `"fed_agi"`) fell silently to federal AGI; now a closed type, so a
misspelt start no longer compiles. `name` is the former text. -/
inductive StartFigure where
  | federalAgi | federalTaxableIncome | grossIncome
  deriving Repr, BEq, DecidableEq, Inhabited

def StartFigure.name : StartFigure → String
  | .federalAgi => "federal_agi" | .federalTaxableIncome => "federal_taxable_income" | .grossIncome => "gross_income"

instance : ToString StartFigure := ⟨StartFigure.name⟩

/-- The state's standard deduction: its own `amounts` (`stdSingle` …), the `federal` one, or none (`noStd`, the former
`"none"`). L058 (reviewer D4 2026-12-12): was a String (`"amounts" | "federal" | "none"`). -/
inductive StdRule where
  | amounts | federal | noStd
  deriving Repr, BEq, DecidableEq, Inhabited

def StdRule.name : StdRule → String
  | .amounts => "amounts" | .federal => "federal" | .noStd => "none"

instance : ToString StdRule := ⟨StdRule.name⟩

/-- How the state treats social security benefits (L057, reviewer D4 2026-12-12: was a String; the Michigan-style
`"age_tiers"` was missing from the documented list and one table had `"fed"`, which fell silently to the federal rule):
`full` exclusion, the `federal` taxable part, exclusion when federal AGI is below a limit (`agiBelow`, `"agi_below"`),
or the age tiers of the pension subtraction (`ageTiers`). -/
inductive SsRule where
  | full | federal | agiBelow | ageTiers
  deriving Repr, BEq, DecidableEq, Inhabited

/-- How a married couple files (L057, reviewer D4 2026-12-12: was a String): `joint`, `separateCombined` (separate returns
on one form), `combinedDivisible`, `mfjDoubleSingle` (joint brackets twice the single ones). -/
inductive MarriageRule where
  | joint | separateCombined | combinedDivisible | mfjDoubleSingle
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The pension subtraction base: none (`""`) or `gross` of social security. L057 (reviewer D4 2026-12-12): was a String compared with literals; now a closed type, so a
misspelt table value no longer compiles. `name` is the former text. -/
inductive PenLessSs where
  | none_ | gross
  deriving Repr, BEq, DecidableEq, Inhabited

def PenLessSs.name : PenLessSs → String
  | .none_ => ""
  | .gross => "gross"

instance : ToString PenLessSs := ⟨PenLessSs.name⟩

/-- The part-year/nonresident proration method: none (`""`), the ratio of state-source income applied before credits, after credits, or after the exemption credit. L057 (reviewer D4 2026-12-12): was a String compared with literals; now a closed type, so a
misspelt table value no longer compiles. `name` is the former text. -/
inductive NonresMethod where
  | none_ | ratioBeforeCredits | ratioAfterCredits | ratioAfterExemptionCredit
  deriving Repr, BEq, DecidableEq, Inhabited

def NonresMethod.name : NonresMethod → String
  | .none_ => ""
  | .ratioBeforeCredits => "ratio_before_credits"
  | .ratioAfterCredits => "ratio_after_credits"
  | .ratioAfterExemptionCredit => "ratio_after_exemption_credit"

instance : ToString NonresMethod := ⟨NonresMethod.name⟩

/-- The credit for tax paid to another state: none (`""`), limited by the ratio of other-state income to state AGI (`ratio_tax_left`) or to taxable income (`ratio_tax_left_taxable`). L057 (reviewer D4 2026-12-12): was a String compared with literals; now a closed type, so a
misspelt table value no longer compiles. `name` is the former text. -/
inductive OtherCreditMethod where
  | none_ | ratioTaxLeft | ratioTaxLeftTaxable
  deriving Repr, BEq, DecidableEq, Inhabited

def OtherCreditMethod.name : OtherCreditMethod → String
  | .none_ => ""
  | .ratioTaxLeft => "ratio_tax_left"
  | .ratioTaxLeftTaxable => "ratio_tax_left_taxable"

instance : ToString OtherCreditMethod := ⟨OtherCreditMethod.name⟩

/-- One state's 2026 income tax parameters. **Year (L055, reviewer D4 2026-12-12):** a 2026 record only; the year is not a
field because the engine that reads it answers no other year: `engineCompute` starts with `guard (g.year == 2026)`, so
a line of any other year gets nothing from it (2025 lines use the 2025 state code in `States`). -/
structure StateParams where
  /-- L057 D5: the jurisdiction (was its USPS code as a String) -/
  state : UsState
  stateName : String
  start : StartFigure
  addMuni : Bool := false
  brSingle : List (Int × Int) := []   -- (upper bound of taxable income, marginal rate in bp)
  brMfj : List (Int × Int) := []
  brHoh : List (Int × Int) := []
  brMfs : List (Int × Int) := []
  flat : Bool := false
  flatBp : Int := 0
  stdRule : StdRule := .amounts
  stdSingle : Int := 0
  stdMfj : Int := 0
  stdHoh : Int := 0
  stdMfs : Int := 0
  stdExtra65Single : Int := 0      -- addition per filer aged 65 or more (unmarried filer)
  stdExtra65Mfj : Int := 0         -- addition per spouse aged 65 or more (married filers)
  stdExtraBlindSingle : Int := 0   -- addition per blind filer (unmarried)
  stdExtraBlindMfj : Int := 0      -- addition per blind spouse (married)
  itemizedFederal : Bool := false  -- itemized deductions equal the federal Schedule A total
  itemizedAllowed : Bool := false
  itemizedLessStateTax : Bool := false  -- the state's own income tax deducted on federal Schedule A is removed (household `stateIncomeTaxDeducted`)
  exTaxpayer : Int := 0
  exTaxpayerHoh : Int := -1         -- the filer's own exemption for head of household (-1 = exTaxpayer)
  exSpouse : Int := 0
  exDependent : Int := 0
  exAge65 : Int := 0
  exBlind : Int := 0
  exCredit : Bool := false          -- exemptions are a credit against the tax
  phStartSingle : Int := 0
  phStartMfj : Int := 0
  phStartHoh : Int := -1            -- -1 = phStartSingle
  -- standard deduction reduced by the fraction (federal AGI - start) / range, the reduction rounded down to a
  -- multiple of stdPhRound; none when the fraction is at least one (range 0 = no reduction)
  stdPhStartSingle : Int := 0
  stdPhStartMfj : Int := 0
  stdPhStartHoh : Int := 0
  stdPhRangeSingle : Int := 0
  stdPhRangeMfj : Int := 0
  stdPhRangeHoh : Int := 0
  stdPhRound : Int := 1
  phPer : Int := 0
  phStep : Int := 0
  ssRule : SsRule := .federal
  ssBelowSingle : Int := 0
  ssBelowMfj : Int := 0
  penHas : Bool := false
  penMax : Int := 0
  penCapped : Bool := false
  penAgeMin : Nat := 0
  penPerPerson : Bool := true
  -- percentage of the pension excluded, by federal AGI: (federal AGI below, single/hoh bp, mfj bp); the first row whose
  -- bound exceeds federal AGI applies, none = 0; when set, `penMax` is not used
  penPctTable : List (Int × Int × Int) := []
  -- the exclusion also covers the filer's own IRA distributions (adult `iraDistributions`), for a filer of at least
  -- `penIraAgeMin` years (the 59 1/2 tests are read as age 60 or more in whole years)
  penIra : Bool := false
  penIraAgeMin : Nat := 0
  -- model review, 2 Dec 2026 (US-01): "gross" = the capped exclusion of each filer is reduced by the social security
  -- benefits that filer received (36 M.R.S. 5122 (2) (M-2) (1) (a) (ii)); "" = no reduction
  penLessSs : PenLessSs := .none_
  -- model review, 2 Dec 2026 (US-01, Colorado): ssRule "age_tiers" = per filer, by age at the end of the year: 65 or more:
  -- the taxable social security in full and other pension income up to `penMax65` less that social security; from
  -- `penAgeMin` to 64: with federal AGI not above `ssBelowSingle` / `ssBelowMfj` the taxable social security in full and
  -- pension up to `penMax` less it, above that AGI social security and pension together up to `penMax`; younger: none
  -- (Colorado DOR, Income Tax Topics: Social Security, Pensions and Annuities; C.R.S. 39-22-104 (4) (f), (g)). The
  -- taxable social security of a joint return is shared by the benefits each filer received.
  penMax65 : Int := 0
  -- per filer: the amounts withheld from wages for social security and Medicare (7.65 % of wages) are deducted, at
  -- most this amount each (M.G.L. c. 62 s. 3 B (a) (3)); 0 = no such deduction
  payrollDedMax : Int := 0
  -- standard deduction by a published table: rows (state AGI less than, single, mfj, hoh, mfs); the first
  -- row whose bound exceeds state AGI applies, none = 0; when set it replaces the amounts and the phase-out
  stdTable : List (Int × Int × Int × Int × Int) := []
  cgPct : Int := 0
  -- share (basis points) of dividends taken off state income; the household dividend amount is read as
  -- qualified dividends (e.g. N.D.C.C. 57-38-30.3(2)(d)(2), forty percent)
  divPct : Int := 0
  usOblig : Bool := true
  credits : List Credit26 := []
  -- amounts added to the tax before credits, each a step table by state AGI:
  -- (state AGI up to, single, mfj, hoh, mfs); the first row whose bound is at least the AGI applies
  addTables : List (List (Int × Int × Int × Int × Int)) := []
  -- a decimal of the tax (after the added amounts) taken off before the other credits, by state AGI, in bp
  pctTaxTable : List (Int × Int × Int × Int × Int) := []
  marriage : MarriageRule := .joint
  -- nonresident tax on state-source income: "" (none modelled), "ratio_before_credits" (tax as if a resident times
  -- state-source income / state income, credits not given), "ratio_after_credits" (tax as if a resident after the
  -- nonrefundable credits, times the same fraction) or "ratio_after_exemption_credit" (after the exemption credit only); `nonresReciprocal`: states whose residents' wages are not taxed
  nonres : NonresMethod := .none_
  nonresReciprocal : List String := []
  -- resident credit for income tax paid to another state: "" (none), "ratio_tax_left" (min of the other state's tax and
  -- the tax after nonrefundable credits times other-state income / state income; "ratio_tax_left_taxable": the
  -- same over taxable income); `otherCreditInputs`: also price the
  -- inputs `otherStateTaxPaid` / `otherStateIncome` here (false where another module already does)
  otherCredit : OtherCreditMethod := .none_
  otherCreditInputs : Bool := false
  -- the nonresident ratio (`nonres` method) also applies to a resident for less than the entire year (`part_year`)
  partYear : Bool := false
  cites : String := ""
  notModelled : List String := []
  deriving Inhabited

/-- Federal figures of the 2026 Form 1040 model with the routed extra incomes. -/
structure Fed26 where
  agi : Int
  ti : Int
  eitc : Int
  std : Int
  itemized : Int
  taxBeforeCredits : Int := 0       -- Form 1040 line 18 (regular tax + AMT): the IRC 26(a) limit for the IRC 21 credit

def fed26? (g : CanonGlobal) (raw : Json) : Option Fed26 :=
  let a := routedAdd g
  match Compare26.parseCanon raw with
  | .error _ => none
  | .ok c =>
    let c := { c with
      interest := c.interest + a.interest
      dividends := c.dividends + a.dividends
      capitalGains := c.capitalGains + a.capitalGains
      rentalIncome := c.rentalIncome + a.rentalIncome }
    let r := Compare26.Us.compute c
    some { agi := r.agi, ti := r.ti, eitc := r.eitc, std := r.std, itemized := r.itemized, taxBeforeCredits := r.regular + r.amt }

/-- Marginal tax in 1/10000 dollar on `x`: each band `(upper, bp)` taxes the part of `x` between the previous bound and
`upper`. -/
def bracketBp (bs : List (Int × Int)) (x : Int) : Int :=
  (bs.foldl (fun (acc : Int × Int) (b : Int × Int) =>
    (acc.1 + pos (min x b.1 - acc.2) * b.2, max acc.2 b.1)) (0, 0)).1

def ceilDiv (a b : Int) : Int := if b ≤ 0 then 0 else (pos a + b - 1) / b

/-- The IRC 32 earned income credit with the 2020 indexed amounts, for state credits fixed to the 2020 federal rules
(68 O.S. 2357.43). Rev. Proc. 2019-44 sec. 3.07 (earned income amount, threshold phaseout amount, single/hoh and
joint); IRC 32(b)(1) percentages; IRC 32(i) investment income limit 3,650 (Rev. Proc. 2019-44 sec. 3.07(2)); with no
qualifying child a filer aged 25 to 64 (IRC 32(c)(1)(A)(ii)(II) as in force for 2020). Statute formula (32(a)),
rounded to the dollar; the IRS table bands of 32(f) are not used. Children: those under 19 (the household input). -/
def eic2020 (kids : Nat) (joint : Bool) (ageOk : Bool) (earned agi invInc : Int) : Int :=
  if invInc > 3650 then 0 else
  if kids == 0 && !ageOk then 0 else
  let (cp, pp, eia, thrS, thrJ) : Int × Int × Int × Int × Int :=
    match kids with
    | 0 => (765, 765, 7030, 8790, 14680)
    | 1 => (3400, 1598, 10540, 19330, 25220)
    | 2 => (4000, 2106, 14800, 19330, 25220)
    | _ => (4500, 2106, 14800, 19330, 25220)
  let thr := if joint then thrJ else thrS
  let scaled := pos (min (cp * min (pos earned) eia) (cp * eia - pp * pos (max agi earned - thr)))
  divR .halfUp scaled 10000

/-- L057 (reviewer D6 2026-12-12): the filing status the engine computes with, was a String ("single", "mfj", "mfs",
"hoh") compared in some forty places; `code` is the text printed in the statutes, as before. -/
inductive StFiling where
  | single | mfj | mfs | hoh | qss
  deriving Repr, Inhabited, DecidableEq

def StFiling.code : StFiling → String
  | .single => "single" | .mfj => "mfj" | .mfs => "mfs" | .hoh => "hoh" | .qss => "qss"

instance : ToString StFiling := ⟨StFiling.code⟩

structure Eng where
  filing : StFiling
  fedAgi : Int
  stAgi : Int            -- the starting figure after additions and exclusions
  deductions : Int       -- standard or itemized
  exemptions : Int       -- exemption total (a deduction, or a credit when `exCredit`)
  taxable : Int
  gross : Int            -- tax before credits
  credit : Int           -- credits applied (refundable ones in full)
  taxLeft : Int := 0     -- tax after the exemption and nonrefundable credits (before refundable ones)
  exCr : Int := 0        -- exemption credit (and tax decimal) applied first
  deriving Inhabited

def schedule (p : StateParams) (filing : StFiling) : List (Int × Int) :=
  let b := if filing == UsGlobal.StateEngine26.StFiling.mfj then p.brMfj else if filing == UsGlobal.StateEngine26.StFiling.hoh then p.brHoh else if filing == UsGlobal.StateEngine26.StFiling.mfs then p.brMfs else p.brSingle
  if b.isEmpty then p.brSingle else b

/-- Ark. Code 26-51-201 (a) (4) (B)-(C) as amended by Act 1 of 2026 (1st Ex. Sess.), tax years from 1 Jan 2026: net income
above $94,700 is taxed "From $0 to $4,700: 2%", "From $4,701 and above: 3.7%", less a bracket adjustment of $290 for
$94,701-$94,800 falling by $10 each $100 to $10 for $97,501-$97,600. Dollars x bp, as `bracketBp`. -/
def arHighBp (x : Int) : Int :=
  let base := 4700 * 200 + pos (x - 4700) * 370
  let adj := if x ≤ 97600 then (290 - 10 * ((x - 94701) / 100)) * 10000 else 0
  base - adj

def taxBp (p : StateParams) (filing : StFiling) (x : Int) : Int :=
  if p.flat then pos x * p.flatBp
  else if p.state == UsState.AR && x > 94700 then arHighBp x
  else bracketBp (schedule p filing) (pos x)

-- NMSA 1978 § 7-2-2(S) (2026): resident means an individual domiciled in New Mexico during any part of the
-- taxable year or physically present in New Mexico for 185 days or more during the taxable year.
private def nmIsResident (h : Lean.Json) : Bool :=
  let days := TaxKernel.K.«daysInState».int h
  let dom := (TaxKernel.K.«domicile».str h).toLower
  if days ≥ 185 then true
  else if dom == "nm" || dom == "new mexico" then true
  else if TaxKernel.K.«nonresident».bool h false then false
  else if !(TaxKernel.K.«resident».bool h true) then false
  else if dom != "" && dom != "nm" && dom != "new mexico" then false
  else if days > 0 && days < 185 then false
  else true

-- NMSA 1978 § 7-2-5.2 (2026): age 65+ or blind exemption per qualifying individual by federal AGI.
private def nmEx52Per (filing : StFiling) (fAgi : Int) : Int :=
  let tbl : List (Int × Int) :=
    if filing == UsGlobal.StateEngine26.StFiling.mfs then
      [(15000, 8000), (16500, 7000), (18000, 6000), (19500, 5000),
       (21000, 4000), (22500, 3000), (24000, 2000), (25500, 1000)]
    else if filing == UsGlobal.StateEngine26.StFiling.mfj || filing == UsGlobal.StateEngine26.StFiling.hoh then
      [(30000, 8000), (33000, 7000), (36000, 6000), (39000, 5000),
       (42000, 4000), (45000, 3000), (48000, 2000), (51000, 1000)]
    else
      [(18000, 8000), (19500, 7000), (21000, 6000), (22500, 5000),
       (24000, 4000), (25500, 3000), (27000, 2000), (28500, 1000)]
  match tbl.find? (fun r => fAgi ≤ r.1) with
  | some r => r.2
  | none => 0

-- NMSA 1978 § 7-2-5.8 (2026): low- and middle-income exemption per federal exemption by federal AGI.
private def nmEx58Per (filing : StFiling) (fAgi : Int) : Int :=
  if filing == UsGlobal.StateEngine26.StFiling.mfs then
    if fAgi > 27500 then 0
    else if fAgi ≤ 15000 then 2500
    else pos (2500 - divR .halfUp ((fAgi - 15000) * 20) 100)
  else if filing == UsGlobal.StateEngine26.StFiling.mfj || filing == UsGlobal.StateEngine26.StFiling.hoh then
    if fAgi > 55000 then 0
    else if fAgi ≤ 30000 then 2500
    else pos (2500 - divR .halfUp ((fAgi - 30000) * 10) 100)
  else
    if fAgi > 36667 then 0
    else if fAgi ≤ 20000 then 2500
    else pos (2500 - divR .halfUp ((fAgi - 20000) * 15) 100)

-- NMSA 1978 § 7-2-14(C),(F) (2026): Low-Income Comprehensive Tax Rebate (LICTR) 2021 base table
-- indexed by BLS CPI-U (Sept 2025 = 324.800 / Sept 2021 = 274.310), rounded down to nearest $1.
private def nmLictrTable : List (Int × List Int) :=
  [(1000,  [195, 260, 325, 390, 455, 520]),
   (1500,  [220, 315, 405, 505, 570, 675]),
   (2500,  [220, 315, 405, 505, 570, 705]),
   (7500,  [220, 315, 405, 505, 570, 730]),
   (8000,  [205, 310, 390, 495, 575, 730]),
   (9000,  [185, 285, 375, 480, 575, 700]),
   (10000, [170, 250, 340, 425, 510, 665]),
   (11500, [145, 210, 275, 360, 445, 600]),
   (13000, [130, 185, 235, 295, 365, 480]),
   (14500, [115, 170, 220, 275, 315, 390]),
   (16500, [105, 155, 185, 235, 285, 335]),
   (18000, [100, 130, 165, 210, 250, 300]),
   (19500, [90,  115, 145, 180, 220, 260]),
   (21000, [80,  105, 140, 165, 185, 230]),
   (23000, [80,  105, 140, 165, 185, 230]),
   (24500, [75,  100, 120, 145, 170, 195]),
   (26000, [65,  90,  115, 140, 155, 180]),
   (27500, [55,  80,  105, 130, 140, 170]),
   (29500, [50,  75,  100, 115, 130, 155]),
   (31000, [40,  55,  80,  100, 115, 130]),
   (32500, [35,  50,  65,  80,  100, 105]),
   (34000, [25,  40,  50,  65,  80,  90]),
   (36000, [15,  35,  40,  55,  65,  75])]

private def nmLictrBase (mgi : Int) (exCnt : Int) : Int :=
  if exCnt ≤ 0 || mgi > 36000 then 0 else
  match nmLictrTable.find? (fun r => mgi ≤ r.1) with
  | none => 0
  | some r =>
    let idx := (min 6 (max 1 exCnt) - 1).toNat
    (r.2.drop idx).headD 0

-- NMSA 1978 § 7-2-14.3(C) (2026): local-option low-income property tax rebate percentage (MGI ≤ $24,000).
private def nmProp143Pct (mgi : Int) : Int :=
  let tbl : List (Int × Int) :=
    [(8000, 75), (10000, 70), (12000, 65), (14000, 60), (16000, 55),
     (18000, 50), (20000, 45), (22000, 40), (24000, 35)]
  match tbl.find? (fun r => mgi ≤ r.1) with
  | some r => r.2
  | none => 0

-- NMSA 1978 § 7-2-18(F),(G) (2026): elderly (65+) maximum property tax liability by MGI.
private def nmProp18MaxLiab (resCounty : Bool) (mgi : Int) : Option Int :=
  let base : List (Int × Int) :=
    [(1000, 20), (2000, 25), (3000, 30), (4000, 35), (5000, 40),
     (6000, 45), (7000, 50), (8000, 55), (9000, 60), (10000, 75),
     (11000, 90), (12000, 105), (13000, 120), (14000, 135), (15000, 150)]
  let tbl :=
    if resCounty then
      base ++ [(16000, 165), (17000, 180), (18000, 195), (19000, 210), (20000, 225),
               (21000, 240), (22000, 255), (23000, 270), (24000, 285), (25000, 300)]
    else
      base ++ [(16000, 180)]
  (tbl.find? (fun r => mgi ≤ r.1)).map (fun r => r.2)

def engineCompute (p : StateParams) (g : CanonGlobal) : Option Eng := do
  guard (g.year == 2026)
  let h := hr g
  let f ← fed26? g g.raw
  let fNoSs ← fed26? g (zeroKeys ["socialSecurity"] g.raw)
  let married := g.household.married
  let adults := g.household.adults
  let filers := if married then adults.take 2 else adults.take 1
  let kids := g.household.children
  let rawFs := (TaxKernel.K.«filingStatus».str h).toLower
  -- K.S.A. 79-32,110(a)(1)-(2), 79-32,119(c)(2),(d), 79-32,121(a)(1)-(2),(b)(1) (2026):
  -- honor explicit filingStatus when provided for KS; otherwise keep default inference.
  let filing : StFiling :=
    if (p.state == UsState.KS || p.state == UsState.NM) && rawFs != "" then
      if rawFs == "headofhousehold" || rawFs == "head_of_household" || rawFs == "hoh" then UsGlobal.StateEngine26.StFiling.hoh
      else if rawFs == "marriedfilingseparately" || rawFs == "marriedseparate" || rawFs == "married_separate" || rawFs == "mfs" then UsGlobal.StateEngine26.StFiling.mfs
      else if rawFs == "marriedfilingjointly" || rawFs == "marriedjoint" || rawFs == "married_joint" || rawFs == "mfj" then UsGlobal.StateEngine26.StFiling.mfj
      else UsGlobal.StateEngine26.StFiling.single
    else if married then UsGlobal.StateEngine26.StFiling.mfj else if adults.length == 1 && kids.any (fun c => c.age < 19) then UsGlobal.StateEngine26.StFiling.hoh else UsGlobal.StateEngine26.StFiling.single
  let isMfj := if p.state == UsState.KS || p.state == UsState.NM then filing == UsGlobal.StateEngine26.StFiling.mfj else married
  let isMarriedStd := if p.state == UsState.KS || p.state == UsState.NM then filing == UsGlobal.StateEngine26.StFiling.mfj || filing == UsGlobal.StateEngine26.StFiling.mfs else married
  let ra := routedAdd g
  -- starting figure
  let earnedOf := fun (a : Adult) => a.wages + a.selfEmployment + a.pension
  let retInc := pos (TaxKernel.K.«retirementIncome».int h)
  -- IRA distributions of each filer as in the federal model (26 U.S.C. 408(d)(1)): own distributions, the taxable part
  -- of a conversion, inherited-IRA distributions
  let rawAd := arr (h.getObjValD TaxKernel.K.«adults».name)
  let xOf := fun (i : Nat) => (rawAd.drop i).head?.map Compare.Extra.parseAdultX
  let iraOwnOf := fun (i : Nat) => ((xOf i).map (fun x => pos x.iraDistributions)).getD 0
  let iraOf := fun (i : Nat) => ((xOf i).map (fun x => pos x.iraDistributions + Compare.Extra.conversionTaxable x
    + pos x.inheritedIraDistribution)).getD 0
  let iraTot := isum ((List.range filers.length).map iraOf)
  let grossInc := isum (filers.map earnedOf) + iraTot + retInc + g.household.interest + g.household.dividends
    + g.household.capitalGains + g.household.rentalIncome + ra.interest + ra.dividends + ra.capitalGains + ra.rentalIncome
  let start0 := if p.start == .federalTaxableIncome then f.ti else if p.start == .grossIncome then grossInc else f.agi
  let ssIncl := if p.start == .grossIncome then 0 else pos (f.agi - fNoSs.agi)
  let ssBelow :=
    if p.state == UsState.NM then
      if filing == UsGlobal.StateEngine26.StFiling.mfj || filing == UsGlobal.StateEngine26.StFiling.hoh then 150000 else if filing == UsGlobal.StateEngine26.StFiling.mfs then 75000 else 100000
    else if filing == UsGlobal.StateEngine26.StFiling.mfj then p.ssBelowMfj else p.ssBelowSingle
  let ssEx := if p.ssRule == .full then ssIncl else if p.ssRule == .agiBelow && f.agi < ssBelow then ssIncl else 0
  -- additions and exclusions
  let addMuni := if p.addMuni then pos (TaxKernel.K.«otherStateMuniInterest».int h) + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h) else 0
  let interest := pos (g.household.interest + ra.interest)
  let usEx := if p.usOblig then min (pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h)) interest else 0
  let ageOf := fun (i : Nat) => ((adults.drop i).head?.map (fun a => a.age)).getD 0
  let pensionOf := fun (i : Nat) => ((adults.drop i).head?.map (fun a => pos a.pension)).getD 0 + (if i == 0 then retInc else 0)
    + (if p.penIra && ageOf i ≥ p.penIraAgeMin then iraOwnOf i else 0)
  let idx := List.range filers.length
  let penPct : Int := match p.penPctTable.find? (fun r => f.agi < r.1) with
    | some r => if married then r.2.2 else r.2.1
    | none => 0
  let capOf := fun (x : Int) =>
    if !p.penPctTable.isEmpty then divR .halfUp (pos x * penPct) BP
    else if p.penCapped then min p.penMax x else x
  let eligible := fun (i : Nat) => ((adults.drop i).head?.map (fun a => decide (a.age ≥ p.penAgeMin))).getD false
  let arMilRetOf := fun (i : Nat) =>
    pos (UsGlobal.StatePitB3.adultKey h i "militaryRetirement")
      + pos (UsGlobal.StatePitB3.adultKey h i "militaryPension")
      + (if i == 0 then pos (TaxKernel.K.«militaryRetirement».int h) + pos (TaxKernel.K.«militaryPension».int h) else 0)
  let penEx :=
    if !p.penHas then 0
    else if p.penPerPerson then isum (idx.map (fun i => if eligible i then
        (if p.state == UsState.KY then
          -- KRS 141.019(1)(g), Schedule P: pre-1998 federal/KY state/local govt service 100% exempt,
          -- post-1997 retirement distributions excluded up to $31,110 per person
          let prePct := min 100 (pos (UsGlobal.StatePitB3.adultKey h i "kyPre1998GovPensionPct"))
          let preAmt := pos (UsGlobal.StatePitB3.adultKey h i "kyPre1998GovPension")
          let preEx := max (divR .halfUp (pensionOf i * prePct) 100) preAmt
          if preEx > 0 then min (pensionOf i) (preEx + p.penMax) else capOf (pensionOf i)
         else if p.state == UsState.AR then
          -- Ark. Code §§ 26-51-307(a),(e),(f) (Act 358 of 2023, 2026): military retirement/survivor benefits
          -- are 100% exempt; if military retirement < $6,000, remaining employer retirement is exempt up to
          -- ($6,000 - militaryRetirement); if >= $6,000, the $6,000 regular retirement exemption is unavailable.
          let mil := min (arMilRetOf i) (pensionOf i)
          let reg := pos (pensionOf i - mil)
          mil + min reg (pos (p.penMax - mil))
         else if p.penLessSs == .gross && p.penCapped && p.penPctTable.isEmpty then
          min (pos (p.penMax - UsGlobal.StatePitB3.adultKey h i "socialSecurity")) (pensionOf i)
         else capOf (pensionOf i)) else 0))
    else if idx.any eligible then capOf (isum (idx.map pensionOf)) else 0
  let ssGrossOf := fun (i : Nat) => pos (UsGlobal.StatePitB3.adultKey h i "socialSecurity")
  let ssGrossTot := isum (idx.map ssGrossOf)
  let tierEx := isum (idx.map (fun i =>
    let s := if ssGrossTot ≤ 0 then 0 else ssIncl * ssGrossOf i / ssGrossTot
    let pn := pensionOf i
    if ageOf i ≥ 65 then s + min pn (pos (p.penMax65 - s))
    else if ageOf i ≥ p.penAgeMin then (if f.agi ≤ ssBelow then s + min pn (pos (p.penMax - s)) else min (s + pn) p.penMax)
    else 0))
  let ssEx := if p.ssRule == .ageTiers then 0 else ssEx
  let penEx := if p.ssRule == .ageTiers then tierEx else penEx
  -- S.C. Code § 12-6-1170(A)(1) (tax year 2026): up to $3,000 qualified retirement income deduction per original owner under age 65;
  -- at age 65+, the $10,000 (A)(1) deduction reduces the $15,000 (B) resident deduction dollar-for-dollar (modelled by exAge65 = 15000).
  let penEx :=
    if p.state == UsState.SC then
      isum (idx.map (fun i => if ageOf i < 65 then min 3000 (pensionOf i) else 0))
    else penEx
  let gain := pos (g.household.capitalGains + ra.capitalGains)
  -- Ark. Code § 26-51-815(b)-(c) (2026; 2025 AR1000D): 50% of net long-term capital gain up to $10,000,000
  -- and 100% of net long-term capital gain above $10,000,000 is exempt; short-term capital gains are 100% taxable.
  let arLtcg := pos (TaxKernel.K.«longTermCapitalGains».int h)
  let arExtraLtcg : Int := if p.state == UsState.AR && gain == 0 && arLtcg > 0 then arLtcg else 0
  let cgEx :=
    if p.state == UsState.AR && arLtcg > 0 then divR .halfUp (min arLtcg 10000000) 2 + pos (arLtcg - 10000000)
    else divR .halfUp (gain * p.cgPct) BP
  let divEx := divR .halfUp (pos (g.household.dividends + ra.dividends) * p.divPct) BP
  let payDed := if p.payrollDedMax > 0 then
      isum (filers.map (fun a => min p.payrollDedMax (divR .halfUp (pos a.wages * 765) 10000))) else 0
  -- K.S.A. 79-32,117(b) (additions: out-of-state muni bond interest, state income tax deducted)
  -- and 79-32,117(c) (subtractions: federal/military pensions, 529/ABLE/FTHB $3k/$6k, adoption $6k/$12k, organ donor $5k)
  let ksAdd := if p.state == UsState.KS then
      pos (TaxKernel.K.«outOfStateMuniInterest».int h) + pos (TaxKernel.K.«stateIncomeTaxDeductedInAgi».int h)
    else 0
  let ksSub := if p.state == UsState.KS then
      let cap36 := if isMfj then 6000 else 3000
      let capAd := if isMfj then 12000 else 6000
      pos (TaxKernel.K.«federalPension».int h) + pos (TaxKernel.K.«militaryPension».int h)
        + min cap36 (pos (TaxKernel.K.«ks529Contribution».int h))
        + min cap36 (pos (TaxKernel.K.«ksAbleContribution».int h))
        + min cap36 (pos (TaxKernel.K.«ksFthbContribution».int h))
        + min capAd (pos (TaxKernel.K.«ksAdoptionExpenses».int h))
        + min 5000 (pos (TaxKernel.K.«ksOrganDonorExpenses».int h))
    else 0
  -- NMSA 1978 § 7-2-2(B)(2)-(3) (2026): base income adds out-of-state muni bond interest, federal NOL deduction, and PTET credit.
  let nmAdd : Int :=
    if p.state == UsState.NM then
      pos (TaxKernel.K.«muniBondInterestOutOfState».int h)
        + pos (TaxKernel.K.«federalNolDeduction».int h) + pos (TaxKernel.K.«fedNolDeduction».int h)
        + pos (TaxKernel.K.«ptetCredit».int h) + pos (TaxKernel.K.«nmPtetCredit».int h)
    else 0
  -- NMSA 1978 §§ 7-2-2(N)(4),(6), 7-2-5.5, 7-2-5.11, 7-2-5.13 (2026):
  -- NM NOL carryover (up to 20 years), tribal reservation income, active-duty military pay, and $30,000 armed forces retirement pay.
  let nmSub : Int :=
    if p.state == UsState.NM then
      let nolYrs := TaxKernel.K.«nmNolCarryoverYears».int h
      let nmNol := if nolYrs ≤ 20 then pos (TaxKernel.K.«nmNolCarryover».int h) + pos (TaxKernel.K.«stateNolCarryover».int h) else 0
      let tribal := if TaxKernel.K.«tribalMemberDomiciledOnReservation».bool h true then pos (TaxKernel.K.«tribalReservationIncome».int h) else 0
      let activeMil := pos (TaxKernel.K.«activeDutyMilitaryPay».int h)
      let milRet := min 30000 (pos (TaxKernel.K.«militaryRetirementPay».int h) + pos (TaxKernel.K.«armedForcesRetirementPay».int h))
      -- NMSA 1978 § 7-2-2(B)(5) (tax year 2026): excludes lawful state business expenses disallowed federally under IRC § 280E.
      let irc280e := pos (TaxKernel.K.«irc280eDisallowedExpenses».int h)
      nmNol + tribal + activeMil + milRet + irc280e
    else 0
  -- Ark. Code § 26-51-306 (2026; 2025 AR1000F Instructions): active-duty military compensation is 100% exempt.
  let arActMil : Int :=
    if p.state == UsState.AR then
      min (isum (filers.map (fun a => pos a.wages)))
        (isum (idx.map (fun i => pos (UsGlobal.StatePitB3.adultKey h i "activeDutyMilitaryPay")))
          + pos (TaxKernel.K.«activeDutyMilitaryPay».int h))
    else 0
  let stAgi :=
    if p.state == UsState.KS && (ksAdd > 0 || ksSub > 0) then
      pos (start0 + addMuni + ksAdd - ssEx - penEx - cgEx - divEx - usEx - payDed - ksSub)
    else if p.state == UsState.NM && (nmAdd > 0 || nmSub > 0) then
      pos (start0 + addMuni + nmAdd - ssEx - penEx - cgEx - divEx - usEx - payDed - nmSub)
    else if p.state == UsState.AR then
      pos (start0 + arExtraLtcg + addMuni - ssEx - penEx - cgEx - divEx - usEx - payDed - arActMil)
    else start0 + addMuni - ssEx - penEx - cgEx - divEx - usEx - payDed
  -- standard or itemized deduction
  let n65 : Int := (filers.filter (fun a => a.age ≥ 65)).length
  let nBlind : Int := (idx.filter (fun i => adultBool h i "blind")).length
  let stdStartF := if filing == UsGlobal.StateEngine26.StFiling.mfj then p.stdPhStartMfj else if filing == UsGlobal.StateEngine26.StFiling.hoh then p.stdPhStartHoh else p.stdPhStartSingle
  let stdRangeF := if filing == UsGlobal.StateEngine26.StFiling.mfj then p.stdPhRangeMfj else if filing == UsGlobal.StateEngine26.StFiling.hoh then p.stdPhRangeHoh else p.stdPhRangeSingle
  let stdCut := fun (s : Int) =>
    if stdRangeF ≤ 0 || f.agi ≤ stdStartF then s
    else if f.agi - stdStartF ≥ stdRangeF then 0
    else
      let rnd := if p.stdPhRound > 0 then p.stdPhRound else 1
      s - (pos s * (f.agi - stdStartF) / stdRangeF) / rnd * rnd
  let stdAmt :=
    if p.start == .federalTaxableIncome then 0
    else if p.stdRule == .federal then (if p.state == UsState.NM && filing == UsGlobal.StateEngine26.StFiling.mfs && married && adults.length ≥ 2 then divR .halfUp f.std 2 else f.std)
    else if p.stdRule == .noStd then 0
    else (if !p.stdTable.isEmpty then
        (match p.stdTable.find? (fun r => stAgi < r.1) with
         | some r => if filing == UsGlobal.StateEngine26.StFiling.mfj then r.2.2.1 else if filing == UsGlobal.StateEngine26.StFiling.hoh then r.2.2.2.1
             else if filing == UsGlobal.StateEngine26.StFiling.mfs then r.2.2.2.2 else r.2.1
         | none => 0)
      else stdCut (if filing == UsGlobal.StateEngine26.StFiling.mfj then p.stdMfj else if filing == UsGlobal.StateEngine26.StFiling.hoh then p.stdHoh else if p.state == UsState.KS && filing == UsGlobal.StateEngine26.StFiling.mfs then p.stdMfs else p.stdSingle))
      + (if isMarriedStd then p.stdExtra65Mfj * n65 + p.stdExtraBlindMfj * nBlind
         else p.stdExtra65Single * n65 + p.stdExtraBlindSingle * nBlind)
  -- K.S.A. 79-32,120(a)(1)(B),(a)(5),(b) (2026): KS itemized deductions electable regardless of federal choice
  let ksItemSum := if p.state == UsState.KS then
      pos (TaxKernel.K.«charitableContributions».int h) + pos (TaxKernel.K.«medicalExpenses».int h)
        + pos (TaxKernel.K.«mortgageInterest».int h) + pos (TaxKernel.K.«propertyTaxesPaid».int h)
    else 0
  let itemAmt := if p.itemizedAllowed && p.start != .federalTaxableIncome then
      (if (h.getObjVal? TaxKernel.K.«itemizedDeductions».name).toOption.isSome then pos (TaxKernel.K.«itemizedDeductions».int h)
       else if p.state == UsState.KS && ksItemSum > 0 then ksItemSum
       else if p.itemizedFederal then pos f.itemized else 0)
    else 0
  let itemAmt := if p.itemizedLessStateTax then
      pos (itemAmt - min itemAmt (pos (TaxKernel.K.«stateIncomeTaxDeducted».int h))) else itemAmt
  -- NMSA 1978 § 7-2-2(N)(2) (2026): net income excludes state and local income and general sales taxes included in federal itemized deductions.
  let itemAmt :=
    if p.state == UsState.NM && itemAmt > 0 then
      let nmSalt := pos (TaxKernel.K.«stateIncomeTaxDeducted».int h)
        + pos (TaxKernel.K.«stateLocalSalesTaxDeducted».int h)
        + pos (TaxKernel.K.«stateSalesTaxDeducted».int h)
      pos (itemAmt - min itemAmt nmSalt)
    else itemAmt
  -- 36 M.R.S. § 5125(4), (7) & 2026 MRS Deduction Phaseout Worksheet: Maine itemized deductions are capped at
  -- $37,100 (2026 indexed) excluding medical and dental expenses, then subject to the § 5124-C(2)/§ 5125(7) phaseout.
  let itemAmt :=
    if p.state == UsState.ME && itemAmt > 0 then
      let med := min itemAmt (pos (if (h.getObjVal? TaxKernel.K.«medicalDeductions».name).toOption.isSome
        then TaxKernel.K.«medicalDeductions».int h else TaxKernel.K.«medicalExpenses».int h))
      stdCut (min (pos (itemAmt - med)) 37100 + med)
    else itemAmt
  let ded := max stdAmt itemAmt
  -- exemptions
  let nKids : Int := if p.state == UsState.KS && kids.isEmpty then pos (TaxKernel.K.«dependents».int h) else kids.length
  let exOwn := if filing == UsGlobal.StateEngine26.StFiling.hoh && p.exTaxpayerHoh ≥ 0 then p.exTaxpayerHoh else p.exTaxpayer
  -- KRS 141.020(3)(a)8: $20 nonrefundable personal credit for Kentucky National Guard members
  let kyGuard : Int :=
    if p.state != UsState.KY then 0 else
    let nAd : Int := (idx.filter (fun i => adultBool h i "kyNationalGuard")).length
    if nAd > 0 then 20 * nAd else if TaxKernel.K.«kyNationalGuard».bool h false then 20 else 0
  -- K.S.A. 79-32,121(a)(4) ($2,320 newborn/stillbirth) and (b)(2) ($2,320 100% disabled veteran)
  let ksExtraEx : Int :=
    if p.state != UsState.KS then 0 else
    let nb := if (h.getObjVal? TaxKernel.K.«newbornCount».name).toOption.isSome then pos (TaxKernel.K.«newbornCount».int h)
      else if TaxKernel.K.«newborn».bool h false || TaxKernel.K.«stillbirth».bool h false then 1 else 0
    let dv := if TaxKernel.K.«disabledVeteran100».bool h false then 1 else 0
    2320 * (nb + dv)
  let nmDep := TaxKernel.K.«isDependent».bool h false || TaxKernel.K.«claimedAsDependent».bool h false
  let nmFedEx : Int := if pos (TaxKernel.K.«exemptions».int h) > 0 then pos (TaxKernel.K.«exemptions».int h) else filers.length + nKids
  let nmMed : Int := pos (TaxKernel.K.«medicalExpenses».int h) + pos (TaxKernel.K.«unreimbursedMedicalExpenses».int h)
  -- NMSA 1978 § 7-2-5.2 (2026): age 65+ or blind exemption up to $8,000 per qualifying individual.
  let nmEx52 : Int := if p.state == UsState.NM then nmEx52Per filing f.agi * (n65 + nBlind) else 0
  -- NMSA 1978 § 7-2-5.8 (2026): low- and middle-income exemption up to $2,500 per federal exemption.
  let nmEx58 : Int := if p.state == UsState.NM then nmEx58Per filing f.agi * nmFedEx else 0
  -- NMSA 1978 § 7-2-5.9 (2026): age 65+ additional $3,000 exemption if unreimbursed medical expenses exceed $28,000.
  let nmEx59 : Int := if p.state == UsState.NM && n65 > 0 && nmMed > 28000 then 3000 else 0
  -- NMSA 1978 §§ 7-2-32, 7-2-36, 7-2-39, 7-2-41(A)(2) (tax year 2026):
  -- NM 529 education trust fund deduction (up to cost of attendance, halved MFS),
  -- organ donation unreimbursed expense deduction (up to $10,000, halved MFS),
  -- MFJ/HoH $4,000 dependent deduction per dependent beyond the first while IRC § 151 is $0 (explicit dependents key),
  -- public school teacher classroom school supplies deduction up to $1,000/yr.
  let nmNetDed : Int :=
    if p.state != UsState.NM then 0 else
    let nm529Raw := pos (TaxKernel.K.«nm529Contribution».int h)
    let nm529Coa := pos (TaxKernel.K.«nm529CostOfAttendance».int h)
    let nm529Cap := if nm529Coa > 0 then min nm529Raw nm529Coa else nm529Raw
    let nm529 := if filing == UsGlobal.StateEngine26.StFiling.mfs then divR .halfUp nm529Cap 2 else nm529Cap
    let nmOrgRaw := min 10000 (pos (TaxKernel.K.«organDonationExpenses».int h))
    let nmOrg := if filing == UsGlobal.StateEngine26.StFiling.mfs then divR .halfUp nmOrgRaw 2 else nmOrgRaw
    let nmDepN := pos (TaxKernel.K.«dependents».int h) + pos (TaxKernel.K.«nmDependents».int h)
    let nmDepDed := if !nmDep && (filing == UsGlobal.StateEngine26.StFiling.mfj || filing == UsGlobal.StateEngine26.StFiling.hoh) && nmDepN > 1 then 4000 * (nmDepN - 1) else 0
    let nmTeach := if !nmDep then min 1000 (pos (TaxKernel.K.«teacherSupplies».int h)) else 0
    nm529 + nmOrg + nmDepDed + nmTeach
  -- Ark. Code § 26-51-501 (2026_Final_AR1000ES_2.pdf; 2025 AR1000F Instructions): $29 credit per deaf filer and
  -- $29 "65 Special" credit per filer age 65+ who does not claim a retirement income exemption under § 26-51-307.
  let arExtraCr : Int :=
    if p.state != UsState.AR then 0 else
    let nDeaf : Int := (idx.filter (fun i => adultBool h i "deaf")).length
    let n65Spec : Int := (idx.filter (fun i => ageOf i ≥ 65 && pensionOf i == 0 && arMilRetOf i == 0)).length
    29 * (nDeaf + n65Spec)
  let exRaw := exOwn + (if isMfj then p.exSpouse else 0) + p.exDependent * nKids + p.exAge65 * n65 + p.exBlind * nBlind + kyGuard + ksExtraEx + nmEx52 + nmEx58 + nmEx59 + arExtraCr + nmNetDed
  let phStart := if filing == UsGlobal.StateEngine26.StFiling.mfj then p.phStartMfj else if filing == UsGlobal.StateEngine26.StFiling.hoh && p.phStartHoh ≥ 0 then p.phStartHoh else p.phStartSingle
  let phRed := if p.phPer > 0 && p.phStep > 0 && stAgi > phStart then p.phPer * ceilDiv (stAgi - phStart) p.phStep else 0
  let exTot := pos (exRaw - phRed)
  let exDed := if p.exCredit then 0 else exTot
  -- S.C. Code § 12-6-4910(1) (2026 Act 110 § 4, effective for tax years beginning after 2025):
  -- resident filing threshold is base SCIAD (§ 12-6-1140(15)(a)) plus age-65+ deduction (§ 12-6-1170(B)).
  let scBaseSciad := if filing == UsGlobal.StateEngine26.StFiling.mfj then p.stdMfj else if filing == UsGlobal.StateEngine26.StFiling.hoh then p.stdHoh else p.stdSingle
  let scBelowFilingThreshold := p.state == UsState.SC && !(TaxKernel.K.«nonresident».bool h false)
    && pos (start0 + addMuni - ssEx - usEx) ≤ scBaseSciad + p.exAge65 * n65
  -- NMSA 1978 § 7-2-5.7 (2026): individual age 100+ who is not a dependent is exempt from NM individual income tax.
  let nmAll100 := p.state == UsState.NM && !nmDep && !filers.isEmpty && filers.all (fun a => a.age ≥ 100)
  -- S.C. Code § 12-6-4910(1) only says who must file a return; the tax of § 12-6-510(A)
  -- ("a tax is imposed on the South Carolina taxable income of individuals") is not waived below it, so the filing
  -- threshold no longer zeroes the taxable income (scBelowFilingThreshold is kept for notes only).
  let _ := scBelowFilingThreshold
  let taxable := if nmAll100 then 0 else pos (stAgi - ded - exDed)
  -- tax
  let gross :=
    if married && p.marriage == .separateCombined && filers.length == 2 then
      let a0 := adults.headD default
      let a1 := (adults.drop 1).headD default
      let e0 := pos (earnedOf a0)
      let e1 := pos (earnedOf a1)
      let b0 := if e0 + e1 > 0 then divR .halfUp (stAgi * e0) (e0 + e1) else divR .halfUp stAgi 2
      let b1 := stAgi - b0
      let sd := if p.stdRule == .federal then divR .halfUp f.std 2
        else if p.stdRule == .noStd || p.start == .federalTaxableIncome then 0
        else (if p.stdMfs > 0 then p.stdMfs else p.stdSingle)
      let sdx := fun (i : Nat) (a : Adult) => if p.stdRule != .amounts || p.start == .federalTaxableIncome then 0
        else (if a.age ≥ 65 then p.stdExtra65Mfj else 0) + (if adultBool h i "blind" then p.stdExtraBlindMfj else 0)
      let hi0 := e0 ≥ e1
      let own := fun (a : Adult) => p.exTaxpayer + (if a.age ≥ 65 then p.exAge65 else 0)
      let x0 := if p.exCredit then 0 else own a0 + (if hi0 then p.exDependent * nKids else 0)
      let x1 := if p.exCredit then 0 else own a1 + (if hi0 then 0 else p.exDependent * nKids)
      let sepBp := taxBp p UsGlobal.StateEngine26.StFiling.mfs (b0 - sd - sdx 0 a0 - x0) + taxBp p UsGlobal.StateEngine26.StFiling.mfs (b1 - sd - sdx 1 a1 - x1)
      -- Ark. Code §§ 26-51-201, 26-51-430 (2025 AR1000F Instructions, 2026_Final_AR1000ES_2.pdf): married filers
      -- may elect Filing Status 2 (MFJ combined, $4,940 std ded) or Filing Status 4 (MFS on same return, $2,470 each),
      -- taking the lower tax unless filingStatus explicitly requests Status 2 or Status 4 (or one spouse has negative income).
      let useBp :=
        if p.state == UsState.AR then
          let jntBp := taxBp p UsGlobal.StateEngine26.StFiling.mfj taxable
          if b0 < 0 || b1 < 0 then jntBp
          else if rawFs == "mfj" || rawFs == "marriedjoint" || rawFs == "married_joint" || rawFs == "marriedfilingjointly" || rawFs == "status2" then jntBp
          else if rawFs == "mfs" || rawFs == "marriedseparate" || rawFs == "married_separate" || rawFs == "marriedfilingseparately" || rawFs == "status4" then sepBp
          else min sepBp jntBp
        else sepBp
      divR .halfUp useBp BP
    else if married && p.marriage == .combinedDivisible && filers.length == 2 then
      -- one combined return: each spouse is taxed on own income on the separate schedule; the total
      -- deductions and exemptions may be divided between the spouses in any manner; the lower of this and
      -- the joint computation applies (the filer chooses the method with the least tax)
      let a0 := adults.headD default
      let a1 := (adults.drop 1).headD default
      let e0 := pos (earnedOf a0)
      let e1 := pos (earnedOf a1)
      let b0 := if e0 + e1 > 0 then divR .halfUp (stAgi * e0) (e0 + e1) else divR .halfUp stAgi 2
      let b1 := stAgi - b0
      let allw := pos (ded + exDed)
      let ks : List Int := 0 :: (schedule p UsGlobal.StateEngine26.StFiling.mfs).map (fun b => b.1)
      let cands : List Int := [0, allw] ++ ks.map (fun k => b0 - k) ++ ks.map (fun k => allw - b1 + k)
      let cands := cands.map (fun a => max 0 (min allw a))
      let tOf := fun (a : Int) => taxBp p UsGlobal.StateEngine26.StFiling.mfs (b0 - a) + taxBp p UsGlobal.StateEngine26.StFiling.mfs (b1 - (allw - a))
      let best := cands.foldl (fun m a => min m (tOf a)) (tOf 0)
      divR .halfUp (min best (taxBp p UsGlobal.StateEngine26.StFiling.mfj taxable)) BP
    else if married && p.marriage == .mfjDoubleSingle then
      divR .halfUp (2 * taxBp p UsGlobal.StateEngine26.StFiling.single (taxable / 2)) BP
    else
      -- NMSA 1978 § 7-2-7(D) (2026): lump-sum distribution taxed at 5x tax difference on 20% of lump sum.
      let nmLump := if p.state == UsState.NM && !nmAll100 then pos (TaxKernel.K.«lumpSumDistribution».int h) else 0
      let nmLumpBp := if nmLump > 0 then 5 * pos (taxBp p filing (taxable + divR .halfUp nmLump 5) - taxBp p filing taxable) else 0
      divR .halfUp (taxBp p filing taxable + nmLumpBp) BP
  -- credits in order: the exemption credit first
  -- 26 U.S.C. 21 (2026 percentages, OBBBA): the federal child and dependent care credit before the 26 limit,
  -- from the household's care expenses, for credits stated as a percentage of the federal credit
  let kids13 := (kids.filter (fun c => c.age < 13)).length
  let eh := (filers.head?.map (fun a => a.wages + a.selfEmployment)).getD 0
  let es := ((filers.drop 1).head?.map (fun a => a.wages + a.selfEmployment)).getD 0
  let fFiling : TaxCode.Individual.Filing := if married then .mfj else if filing == UsGlobal.StateEngine26.StFiling.hoh then .hoh else .single
  let fedCdcc := TaxCode.Individual.D.cdcc2026 fFiling kids13 (UsGlobal.StatePitB.hhAdultSum h "childCareExpenses") 0 eh es f.agi
  -- step tables by state AGI (rows: bound, single, mfj, hoh, mfs; "more than / less than or equal to" bands)
  let pick := fun (rows : List (Int × Int × Int × Int × Int)) =>
    match rows.find? (fun r => stAgi ≤ r.1) with
    | some r => if filing == UsGlobal.StateEngine26.StFiling.mfj then r.2.2.1 else if filing == UsGlobal.StateEngine26.StFiling.hoh then r.2.2.2.1
        else if filing == UsGlobal.StateEngine26.StFiling.mfs then r.2.2.2.2 else r.2.1
    | none => 0
  let gross := gross + isum (p.addTables.map pick)
  let take := fun (rem c : Int) => min (pos rem) (pos c)
  let pctT := if p.pctTaxTable.isEmpty then 0 else divR .halfUp (gross * pick p.pctTaxTable) BP
  let ex0 := (if p.exCredit then take gross exTot else 0) + take (gross - (if p.exCredit then take gross exTot else 0)) pctT
  let step := fun (acc : Int × Int) (c : Credit26) =>   -- (tax left, credit applied)
    let amt : Int :=
      if c.kind == .perDependent then
        let ks := if c.ageUnder > 0 then kids.filter (fun k => k.age < c.ageUnder) else kids
        let n : Int := if c.maxKids > 0 then min c.maxKids (ks.length : Int) else (ks.length : Int)
        let nY : Int := if c.youngUnder > 0 then min n ((ks.filter (fun k => k.age < c.youngUnder)).length : Int) else 0
        let raw := c.amount * (n - nY) + c.youngAmount * nY
        let st := if filing == UsGlobal.StateEngine26.StFiling.mfj then c.phStartMfj else if filing == UsGlobal.StateEngine26.StFiling.hoh then c.phStartHoh else c.phStartSingle
        let red := if c.phPer > 0 && c.phStep > 0 && stAgi > st then c.phPer * ceilDiv (stAgi - st) c.phStep else 0
        pos (raw - red)
      else if c.kind == .perPerson then c.amount * filers.length
      else if c.kind == .pctFederalEitc then
        let rate : Int :=
          if c.pctByKids.isEmpty then (if nKids ≤ 0 && c.pctNoKids > 0 then c.pctNoKids else c.pctBp)
          else if nKids ≤ 0 then 0
          else (c.pctByKids.drop (min (nKids.toNat - 1) (c.pctByKids.length - 1))).headD 0
        let b := divR .halfUp (f.eitc * rate) BP
        let b := if c.cap > 0 then min c.cap b else b
        b + (if b > 0 && kids.any (fun k => k.age < 19) then c.plusIfChildren else 0)
      else if c.kind == .pctEitc2020 then
        -- earned income: wages and self-employment of the filers, less one half of the SE tax (IRC 32(c)(2)(A),
        -- 164(f)); 92.35 percent times 15.3 percent, halved (the wage base is far above the credit range)
        let se := isum (filers.map (fun a => pos a.selfEmployment))
        let earned := isum (filers.map (fun a => a.wages + a.selfEmployment)) - divR .halfUp (se * 9235 * 765) 100000000
        let inv := pos (g.household.interest + ra.interest) + pos (g.household.dividends + ra.dividends)
          + pos (g.household.capitalGains + ra.capitalGains) + pos (g.household.rentalIncome + ra.rentalIncome)
        let ageOk := filers.any (fun a => 25 ≤ a.age && a.age < 65)
        let nk := (kids.filter (fun k => k.age < 19)).length
        let base := eic2020 nk married ageOk earned f.agi inv
        if c.prorateAgi && f.agi > 0 && stAgi < f.agi then divR .halfUp (base * c.pctBp * pos stAgi) (BP * f.agi)
        else divR .halfUp (base * c.pctBp) BP
      else if c.kind == .pctLowerEarner then
        if married && eh > 0 && es > 0 then divR .halfUp (min c.amount (min eh es) * c.pctBp) BP else 0
      else if c.kind == .pctFederalCdcc then
        let rate : Int :=
          if c.pctRows.isEmpty then c.pctBp
          else match c.pctRows.find? (fun r => stAgi < r.1) with
            | some r => r.2
            | none => 0
        divR .halfUp ((if c.fedLimited then min fedCdcc (pos f.taxBeforeCredits) else fedCdcc) * rate) BP
      else if c.kind == .flat then c.amount
      else if c.kind == .table then
        let nKids : Int := if c.ageUnder > 0 then (kids.filter (fun k => k.age < c.ageUnder)).length else 1
        match c.rows.find? (fun r => (if c.tableOnFedAgi then f.agi else stAgi) ≤ r.1) with
        | some r => nKids * (if filing == UsGlobal.StateEngine26.StFiling.mfj then r.2.2 else r.2.1)
        | none => 0
      else 0
    if c.refundable then (acc.1, acc.2 + pos amt) else (acc.1 - take acc.1 amt, acc.2 + take acc.1 amt)
  -- KRS 141.066(1)-(3) & 2026 HHS Poverty Guidelines (91 FR 1797; KY TY2026 E-File Handbook Pub 1345):
  -- Family Size Tax Credit (nonrefundable, applied after KRS 141.020(3) personal credits per KRS 141.0205)
  let kyFstc : Int :=
    if p.state != UsState.KY then 0 else
    let fs := min 4 (filers.length + kids.length)
    let thr : Int := if fs ≤ 1 then 15960 else if fs == 2 then 21640 else if fs == 3 then 27320 else 33000
    let mgi : Int := if (h.getObjVal? TaxKernel.K.«kyModifiedGrossIncome».name).toOption.isSome then pos (TaxKernel.K.«kyModifiedGrossIncome».int h)
      else max f.agi stAgi
    let bp : Int :=
      if mgi * 100 ≤ thr * 100 then 10000
      else if mgi * 100 ≤ thr * 104 then 9000
      else if mgi * 100 ≤ thr * 108 then 8000
      else if mgi * 100 ≤ thr * 112 then 7000
      else if mgi * 100 ≤ thr * 116 then 6000
      else if mgi * 100 ≤ thr * 120 then 5000
      else if mgi * 100 ≤ thr * 124 then 4000
      else if mgi * 100 ≤ thr * 127 then 3000
      else if mgi * 100 ≤ thr * 130 then 2000
      else if mgi * 100 ≤ thr * 133 then 1000
      else 0
    take (gross - ex0) (divR .halfUp (pos (gross - ex0) * bp) BP)
  let r := p.credits.foldl step (pos (gross - ex0 - kyFstc), ex0 + kyFstc)
  -- KRS 141.069: Kentucky Education Tuition Tax Credit (25% of federal AOTC/LLC, nonrefundable, not MFS)
  let kyEduCr : Int :=
    if p.state != UsState.KY || filing == UsGlobal.StateEngine26.StFiling.mfs then 0 else
    let fedEdu := pos (TaxKernel.K.«kyEduTuitionFedCredit».int h) +
      isum (idx.map (fun i => pos (UsGlobal.StatePitB3.adultKey h i "fedAotc") + pos (UsGlobal.StatePitB3.adultKey h i "fedLlc")))
    take r.1 (divR .halfUp (fedEdu * 2500) BP)
  -- KRS 141.408(1)-(2)(d) (eff. Jun 27, 2019; 100% for tax years beginning on or after Jan 1, 2021):
  -- Nonrefundable, nontransferable income tax credit equal to 100% of ad valorem property tax timely paid
  -- on business inventory (KRS 132.020(1)(e) / KRS 132.099); applied after other nonrefundable credits per KRS 141.0205.
  let kyInvCr : Int :=
    if p.state != UsState.KY || !(TaxKernel.K.«inventoryTaxTimelyPaid».bool h true) then 0 else
    let paid := isum (idx.map (fun i =>
      pos (UsGlobal.StatePitB3.adultKey h i "inventoryPropertyTaxPaid") +
      pos (UsGlobal.StatePitB3.adultKey h i "kyInventoryPropertyTaxPaid")))
    take (pos (r.1 - kyEduCr)) paid
  -- KRS 141.209(3): Kentucky elective PTET 100% refundable owner credit (Form PTE K-1)
  let kyPtetCr : Int :=
    if p.state != UsState.KY then 0 else
    isum (idx.map (fun i => pos (UsGlobal.StatePitB3.adultKey h i "kyPtetCredit") + pos (UsGlobal.StatePitB3.adultKey h i "kyPtetTaxPaid")))
  -- NMSA 1978 §§ 7-2-14, 7-2-14.3, 7-2-18, 7-2-18.1, 7-2-18.13 (2026): New Mexico refundable rebates & credits.
  let nmRefCr : Int :=
    if p.state != UsState.NM then 0 else
    let ssTot : Int := pos (UsGlobal.StatePitB.hhAdultSum h "socialSecurity")
    let nmMgi : Int :=
      if pos (TaxKernel.K.«modifiedGrossIncome».int h) > 0 then pos (TaxKernel.K.«modifiedGrossIncome».int h)
      else max f.agi (grossInc + ssTot + addMuni + pos (TaxKernel.K.«muniBondInterestOutOfState».int h))
    let nmRes := nmIsResident h
    let nmInmate6Mo := TaxKernel.K.«inmate6Months».bool h false || TaxKernel.K.«nmInmate6Mo».bool h false
    let nmPhys6Mo := TaxKernel.K.«nmPhysicallyPresent6Months».bool h true
    let nmPropTax := pos (TaxKernel.K.«propertyTax».int h) + pos (TaxKernel.K.«propertyTaxPaid».int h) + pos (TaxKernel.K.«propertyTaxesPaid».int h)
    -- § 7-2-14: Low-Income Comprehensive Tax Rebate (LICTR), CPI-U indexed (324.800 / 274.310, rounded down to $1), MFS halved.
    let nmLictr :=
      if nmRes && !nmDep && !nmInmate6Mo && nmPhys6Mo && nmMgi ≤ 36000 then
        let base := nmLictrBase nmMgi (nmFedEx + 2 * n65 + nBlind)
        let adj := Int.tdiv (base * 324800) 274310
        if filing == UsGlobal.StateEngine26.StFiling.mfs then Int.tdiv adj 2 else adj
      else 0
    -- § 7-2-14.3: county-option low-income property tax rebate (35%-75%, MGI ≤ $24,000, cap $350 / $175 MFS).
    let countyLc := (TaxKernel.K.«county».str h).toLower
    let nmHas143County := TaxKernel.K.«nmLowIncomePropTaxCounty».bool h false
      || TaxKernel.K.«localOptionLowIncomePropTaxRebate».bool h false
      || countyLc == "los alamos" || countyLc == "santa fe"
    let nmReb143 :=
      if nmRes && !nmDep && !nmInmate6Mo && nmPhys6Mo && nmPropTax > 0 && nmHas143County && nmMgi ≤ 24000 then
        let pct := nmProp143Pct nmMgi
        let raw := divR .halfUp (nmPropTax * pct) 100
        if filing == UsGlobal.StateEngine26.StFiling.mfs then min 175 (divR .halfUp raw 2) else min 350 raw
      else 0
    -- § 7-2-18: age 65+ property tax rebate (owned property tax or 6% of gross rent over max liability, cap $250 / $125 MFS).
    let nmProp18Due :=
      if nmPropTax > 0 then nmPropTax
      else divR .halfUp (pos (TaxKernel.K.«grossRent».int h + TaxKernel.K.«rentPaid».int h) * 6) 100
    let nmResCounty18 := TaxKernel.K.«nmElderlyPropTaxCountyResolution».bool h false || TaxKernel.K.«elderlyPropTaxResolutionCounty».bool h false
    let nmReb18 :=
      if nmRes && n65 > 0 && !nmDep && !nmInmate6Mo && nmPhys6Mo && nmProp18Due > 0 then
        match nmProp18MaxLiab nmResCounty18 nmMgi with
        | none => 0
        | some maxL =>
          let exc := pos (nmProp18Due - maxL)
          if filing == UsGlobal.StateEngine26.StFiling.mfs then min 125 (divR .halfUp exc 2) else min 250 exc
      else 0
    -- § 7-2-18.1: refundable child day care credit (40% up to $480/child, $1,200 max, MGI ≤ $30,160, less federal CDCC deductible).
    let nmCcExp := UsGlobal.StatePitB.hhAdultSum h "childCareExpenses"
    let nQual15 : Int := (kids.filter (fun c => c.age < 15)).length
    let nmEmpOk :=
      if isMfj then (eh > 0 && es > 0) || ((eh > 0 || es > 0) && TaxKernel.K.«nmSpouseDisabled».bool h false)
      else eh > 0
    let nmDayCare :=
      if nmRes && !nmDep && !(TaxKernel.K.«receivesPublicAssistance».bool h false) && nmMgi ≤ 30160 && nQual15 > 0 && nmCcExp > 0 && nmEmpOk then
        let raw := min 1200 (min (480 * nQual15) (divR .halfUp (nmCcExp * 40) 100))
        let fedDed := min fedCdcc (pos f.taxBeforeCredits)
        let net := pos (raw - fedDed)
        if filing == UsGlobal.StateEngine26.StFiling.mfs then divR .halfUp net 2 else net
      else 0
    -- § 7-2-18.13: refundable $2,800 ($1,400 MFS) credit for age 65+ with ≥ $28,000 unreimbursed medical expenses.
    let nmMedCr :=
      if n65 > 0 && !nmDep && nmMed ≥ 28000 then (if filing == UsGlobal.StateEngine26.StFiling.mfs then 1400 else 2800) else 0
    -- § 7-2-18.16 (tax year 2026): refundable $1,500 per special needs adopted child while dependent (MFS halved).
    let nmAdopt :=
      if !nmDep then
        let raw := 1500 * pos (TaxKernel.K.«specialNeedsAdoptedChildren».int h)
        if filing == UsGlobal.StateEngine26.StFiling.mfs then divR .halfUp raw 2 else raw
      else 0
    -- § 7-2-18.34 (tax year 2026): refundable child income tax credit, $25-$600 base per qualifying child by federal AGI,
    -- CPI-U indexed from 2022 (Sep 2025 324.800 / Sep 2022 296.808, rounded down to $1), MFS halved; triggers on explicit qualifyingChildren key.
    let nmCtcN := pos (TaxKernel.K.«qualifyingChildren».int h) + pos (TaxKernel.K.«nmQualifyingChildren».int h)
    let nmCtc :=
      if nmRes && !nmDep && nmCtcN > 0 then
        let base : Int :=
          if f.agi ≤ 25000 then 600
          else if f.agi ≤ 50000 then 400
          else if f.agi ≤ 75000 then 200
          else if f.agi ≤ 100000 then 100
          else if f.agi ≤ 200000 then 75
          else if f.agi ≤ 350000 then 50
          else 25
        let per := Int.tdiv (base * 324800) 296808
        let raw := per * nmCtcN
        if filing == UsGlobal.StateEngine26.StFiling.mfs then divR .halfUp raw 2 else raw
      else 0
    -- § 7-2-18.31 (tax year 2026): refundable new solar market development credit, 10% of purchase/installation cost up to $6,000 (MFS halved).
    let nmSolar :=
      if !nmDep then
        let raw := min 6000 (divR .halfUp (pos (TaxKernel.K.«solarInstallationCost».int h) * 10) 100)
        if filing == UsGlobal.StateEngine26.StFiling.mfs then divR .halfUp raw 2 else raw
      else 0
    -- § 7-2-18.36 (tax year 2026): refundable clean car income tax credit ($3,000 new EV, $2,500 new PHEV/FCV or used EV, $2,000 used PHEV/FCV; MFS halved).
    let nmCleanCar :=
      if !nmDep then
        let raw :=
          (if TaxKernel.K.«newElectricVehiclePurchased».bool h false || TaxKernel.K.«newEvPurchased».bool h false then 3000 else 0) +
          (if TaxKernel.K.«newPhevPurchased».bool h false || TaxKernel.K.«newFuelCellVehiclePurchased».bool h false then 2500 else 0) +
          (if TaxKernel.K.«usedElectricVehiclePurchased».bool h false || TaxKernel.K.«usedEvPurchased».bool h false then 2500 else 0) +
          (if TaxKernel.K.«usedPhevPurchased».bool h false || TaxKernel.K.«usedFuelCellVehiclePurchased».bool h false then 2000 else 0)
        if filing == UsGlobal.StateEngine26.StFiling.mfs then divR .halfUp raw 2 else raw
      else 0
    -- § 7-2-18.37 (tax year 2026): refundable clean car charging unit credit, up to $25,000 DC fast charger or $400 other EV charger (MFS halved).
    let nmCharger :=
      if !nmDep then
        let isDc := TaxKernel.K.«dcFastCharger».bool h false
        let dcCost := pos (TaxKernel.K.«dcFastChargerCost».int h) + (if isDc then pos (TaxKernel.K.«evChargerCost».int h) else 0)
        let othCost := if isDc then 0 else pos (TaxKernel.K.«evChargerCost».int h)
        let raw := min 25000 dcCost + min 400 othCost
        if filing == UsGlobal.StateEngine26.StFiling.mfs then divR .halfUp raw 2 else raw
      else 0
    nmLictr + max nmReb143 nmReb18 + nmDayCare + nmMedCr + nmAdopt + nmCtc + nmSolar + nmCleanCar + nmCharger
  -- NMSA 1978 § 7-2-18.35 (tax year 2026): nonrefundable home fire recovery credit up to $50,000 (3-yr carryforward, MFS halved).
  let nmFireCr : Int :=
    if p.state != UsState.NM || nmDep then 0 else
    let raw := min 50000 (pos (TaxKernel.K.«wildfireReplacementCost».int h))
    let cap := if filing == UsGlobal.StateEngine26.StFiling.mfs then divR .halfUp raw 2 else raw
    take r.1 cap
  pure { filing, fedAgi := f.agi, stAgi, deductions := ded, exemptions := exTot, taxable, gross, credit := r.2 + kyEduCr + kyInvCr + kyPtetCr + nmRefCr + nmFireCr, taxLeft := pos (r.1 - kyEduCr - kyInvCr - nmFireCr), exCr := ex0 }

/-- A part-year filer (`arrivalDate` / `departureDate` on an adult of the return) with the state's part-year income
given as `<st>SourceIncome` / `<st>SourceWages` (income while resident plus state-source income while nonresident). -/
def partYearSource (p : StateParams) (g : CanonGlobal) : Option Int :=
  let h := hr g
  let lc := p.state.code.toLower
  let n := if g.household.married then 2 else 1
  let py := ((arr (h.getObjValD TaxKernel.K.«adults».name)).take n).any (fun a =>
    (a.getObjVal? TaxKernel.K.«arrivalDate».name).toOption.isSome || (a.getObjVal? TaxKernel.K.«departureDate».name).toOption.isSome)
  if !p.partYear || p.nonres == .none_ || !py then none else
  if [lc ++ "SourceIncome", lc ++ "SourceWages"].any (fun k => (h.getObjVal? k).toOption.isSome) then
    some (pos (intField h (lc ++ "SourceIncome")) + pos (intField h (lc ++ "SourceWages")))
  else none

/-- S.C. Code § 12-6-1720(2)(a)(i) (2026 Act 110 § 5, effective for tax years beginning after 2025):
nonresident individual prorates the South Carolina Income Adjusted Deduction (SCIAD) in the ratio of
South Carolina adjusted gross income to federal adjusted gross income; resident-only § 12-6-1170(B)
age-65+ deduction and § 12-6-3632 full-year-resident EITC do not apply. -/
def scNonresCharge (p : StateParams) (g : CanonGlobal) (scAgi : Int) : List Charge :=
  match engineCompute p g with
  | none => []
  | some r =>
    let s := pos scAgi
    let proratedSciad := if r.fedAgi ≤ 0 then 0 else divR .halfUp (r.deductions * min s r.fedAgi) r.fedAgi
    let tx := pos (s - proratedSciad)
    let tax := divR .halfUp (taxBp p r.filing tx) BP
    [charge .pit "South Carolina income tax (nonresident)" s (fun _ => tx) (fun _ => tax) (level := .state)
      (statute := s!"South Carolina nonresident income tax, tax year 2026 (S.C. Code §§ 12-6-510(C), 12-6-1720(2)(a)(i), 2026 Act 110 § 5): SC AGI {s}, federal AGI {r.fedAgi}, full SCIAD {r.deductions}, prorated SCIAD {proratedSciad}, taxable {tx}, tax {tax}")]

def engineCharges (p : StateParams) (g : CanonGlobal) : List Charge :=
  -- K.S.A. 79-32,110(d) (2026): estates and trusts fiduciary income taxed at single individual rates
  if g.year == 2026 && p.state == UsState.KS && (TaxKernel.K.«entityType».str (hr g)).toLower == "fiduciary" then
    let ti := pos (TaxKernel.K.«taxableIncome».int (hr g))
    let tax := divR .halfUp (taxBp p UsGlobal.StateEngine26.StFiling.single ti) BP
    [charge .pit "Kansas fiduciary income tax" ti id (fun _ => tax) (level := .state)
      (statute := "K.S.A. 79-32,110(d) (tax year 2026): fiduciary income of estates and trusts taxed at single individual rates (5.2% up to $23,000; $1,196 plus 5.58% over $23,000)")]
  else if p.state == UsState.SC && g.year == 2026 && TaxKernel.K.«nonresident».bool (hr g) false then
    match engineCompute p g with
    | none => []
    | some r =>
      let h := hr g
      let scAgi :=
        if ["scSourceIncome", "scSourceWages"].any (fun k => (h.getObjVal? k).toOption.isSome) then
          pos (TaxKernel.K.«scSourceIncome».int h) + pos (TaxKernel.K.«scSourceWages».int h)
        else r.stAgi
      scNonresCharge p g scAgi
  else
  match engineCompute p g with
  | none => []
  | some r =>
    match partYearSource p g with
    | some src =>
      -- part-year resident: the nonresident ratio of the state's statute on the resident computation;
      -- refundable credits are not applied (not modelled, noted)
      if r.stAgi ≤ 0 then [] else
      let s := min src r.stAgi
      let base := if p.nonres == .ratioAfterCredits then r.taxLeft
        else if p.nonres == .ratioAfterExemptionCredit then pos (r.gross - r.exCr) else r.gross
      let tax := divR .halfUp (pos base * s) r.stAgi
      [charge .pit s!"{p.stateName} income tax (part-year resident)" s (fun _ => r.taxable) (fun _ => tax) (level := .state)
        (statute := s!"{p.stateName} income tax of a resident for part of the year, tax year 2026 ({p.cites}); parameter engine StateEngine26, method {p.nonres}: tax as if a full-year resident {base} times income while resident plus state-source income {s} / state income {r.stAgi}; refundable credits not applied")]
    | none =>
    -- K.S.A. 79-32,110(b) (2026): nonresident tax equals resident tax times modified KS source income / KS AGI
    if g.year == 2026 && p.state == UsState.KS && !(TaxKernel.K.«resident».bool (hr g) true) then
      let h := hr g
      let ksSrc := pos (TaxKernel.K.«ksSourceIncome».int h) + pos (TaxKernel.K.«ksSourceWages».int h)
      if r.stAgi ≤ 0 || ksSrc ≤ 0 then [] else
      let s := min ksSrc r.stAgi
      let tax := divR .halfUp (pos r.gross * s) r.stAgi
      [charge .pit "Kansas income tax (nonresident)" s (fun _ => r.taxable) (fun _ => tax) (level := .state)
        (statute := s!"K.S.A. 79-32,110(b) (tax year 2026): nonresident tax equals resident tax ({r.gross}) times Kansas source income ({s}) / Kansas AGI ({r.stAgi})")]
    else
    -- NMSA 1978 §§ 7-2-2(S), 7-2-11(A) (2026): nonresident tax equals resident tax times NM source income / NM base income.
    if g.year == 2026 && p.state == UsState.NM && !(nmIsResident (hr g)) then
      let h := hr g
      let nmSrc := pos (TaxKernel.K.«nmSourceIncome».int h) + pos (TaxKernel.K.«nmSourceWages».int h)
      if r.stAgi ≤ 0 || nmSrc ≤ 0 then [] else
      let s := min nmSrc r.stAgi
      let tax := divR .halfUp (pos r.gross * s) r.stAgi
      [charge .pit "New Mexico income tax (nonresident)" s (fun _ => r.taxable) (fun _ => tax) (level := .state)
        (statute := s!"NMSA 1978 §§ 7-2-2(S), 7-2-11(A) (tax year 2026): nonresident tax equals resident tax ({r.gross}) times New Mexico source income ({s}) / New Mexico base income ({r.stAgi})")]
    else
    [charge .pit s!"{p.stateName} income tax" (chargeId := some (UsGlobal.ChargeIds.statePit p.state)) r.stAgi (fun _ => r.taxable) (fun _ => r.gross)
      (credit := r.credit) (refundable := true) (level := .state)
      (statute := s!"{p.stateName} income tax, tax year 2026 ({p.cites}); parameter engine StateEngine26: {r.filing} filing, federal AGI {r.fedAgi}, starting figure {p.start}, state income after additions and exclusions {r.stAgi}, deductions {r.deductions}, exemptions {r.exemptions}, taxable income {r.taxable}, tax before credits {r.gross}, credits {r.credit}")]

/-- State-source wages and self-employment income of a household resident elsewhere: the keys `<st>SourceIncome` /
`<st>SourceWages` (state code in lower case) when present, else the wages and self-employment income of the filers whose
`wageState` is `st` (input assumption: that work is done in the state; investment income is not state source). Wages of
a resident of a state in `nonresReciprocal` are left out. -/
def nonresSource (p : StateParams) (st : String) (g : CanonGlobal) : Int :=
  let h := hr g
  let lc := st.toLower
  let ks := [lc ++ "SourceIncome", lc ++ "SourceWages"]
  let recip := p.nonresReciprocal.contains (TaxKernel.K.«usState».str h)
  if ks.any (fun k => (h.getObjVal? k).toOption.isSome) then
    pos (intField h (lc ++ "SourceIncome")) + (if recip then 0 else pos (intField h (lc ++ "SourceWages")))
  else
    let n := if g.household.married then 2 else 1
    isum (((arr (h.getObjValD TaxKernel.K.«adults».name)).take n).map (fun a =>
      if TaxKernel.K.«wageState».str a == st then (if recip then 0 else pos (TaxKernel.K.«wages».int a)) + pos (TaxKernel.K.«selfEmployment».int a) else 0))

/-- The 2026 tax of a nonresident on state-source income (`nonres` method): the resident computation on all income,
then the tax (before credits, or after the nonrefundable credits) times state-source income over state income
(at most one). Refundable credits are not applied. -/
def engineNonresCharges (st : String) (p : StateParams) (g : CanonGlobal) : List Charge :=
  if g.year == 2026 && st == "SC" && TaxKernel.K.«usState».str (hr g) != "SC" then
    let src := nonresSource p "SC" g
    if src ≤ 0 then [] else scNonresCharge p g src
  else
  if g.year != 2026 || p.nonres == .none_ || TaxKernel.K.«usState».str (hr g) == st then [] else
  let src := nonresSource p st g
  if src ≤ 0 then [] else
  match engineCompute p g with
  | none => []
  | some r =>
    if r.stAgi ≤ 0 then [] else
    let s := min src r.stAgi
    let base := if p.nonres == .ratioAfterCredits then r.taxLeft
      else if p.nonres == .ratioAfterExemptionCredit then pos (r.gross - r.exCr) else r.gross
    let tax := divR .halfUp (pos base * s) r.stAgi
    [charge .pit s!"{p.stateName} income tax (nonresident)" s (fun _ => r.taxable) (fun _ => tax) (level := .state)
      (statute := s!"{p.stateName} income tax on a nonresident, tax year 2026 ({p.cites}); parameter engine StateEngine26, method {p.nonres}: tax as if a resident {base} times state-source income {s} / state income {r.stAgi}")]


/-- Resident credit for income tax paid to another state (`otherCredit` = "ratio_tax_left"): for each other engine
state whose nonresident tax this household pays (`engineNonresCharges`), the credit is the smaller of that tax and the
resident tax after nonrefundable credits times that state's source income (at most state income) / state income; the
sum is at most that resident tax. When the household gives `otherStateTaxPaid` the engine prices it only where
`otherCreditInputs` (tax paid, and income `otherStateIncome` / `otherStateSourceIncome`, else all state income), and
then ignores the engine-computed taxes (the input is the full tax paid). -/
def engineOtherCredit (p : StateParams) (others : List (String × StateParams)) (g : CanonGlobal) : List Charge :=
  let h := hr g
  let st := TaxKernel.K.«usState».str h
  -- NMSA 1978 § 7-2-13(A) (2026): resident credit for income tax paid to another state,
  -- capped at NM income tax liability attributable to the out-of-state income.
  if g.year == 2026 && p.state == UsState.NM && (partYearSource p g).isNone && nmIsResident h then
    let paid := pos (TaxKernel.K.«otherStateIncomeTaxPaid».int h) + pos (TaxKernel.K.«otherStateTaxPaid».int h)
    if paid ≤ 0 then [] else
    match engineCompute p g with
    | none => []
    | some r =>
      if r.stAgi ≤ 0 || r.taxLeft ≤ 0 then [] else
      let inc := if (h.getObjVal? TaxKernel.K.«otherStateIncome».name).toOption.isSome then pos (TaxKernel.K.«otherStateIncome».int h)
        else if (h.getObjVal? TaxKernel.K.«otherStateSourceIncome».name).toOption.isSome then pos (TaxKernel.K.«otherStateSourceIncome».int h) else r.stAgi
      let lim := divR .down (r.taxLeft * min (pos inc) r.stAgi) r.stAgi
      let cr := min r.taxLeft (min paid lim)
      if cr ≤ 0 then [] else
      [flatCharge .pit "New Mexico credit for income tax paid to another state" (0 - cr) (level := .state)
        (statute := s!"NMSA 1978 § 7-2-13(A) (tax year 2026): resident credit for tax paid to another state ({paid}), capped at NM tax attributable to out-of-state income ({lim})")]
  else
  if g.year != 2026 || p.otherCredit == .none_ || (partYearSource p g).isSome then [] else
  match engineCompute p g with
  | none => []
  | some r =>
    if r.stAgi ≤ 0 || r.taxLeft ≤ 0 then [] else
    -- denominator: state income, or taxable income for "ratio_tax_left_taxable"
    let den := if p.otherCredit == .ratioTaxLeftTaxable then r.taxable else r.stAgi
    let lim := fun (inc : Int) => if den ≤ 0 then 0 else divR .down (r.taxLeft * min (pos inc) den) den
    let given := (h.getObjVal? TaxKernel.K.«otherStateTaxPaid».name).toOption.isSome
    let parts : List (String × Int × Int) :=
      if given then
        if !p.otherCreditInputs then [] else
        let inc := if (h.getObjVal? TaxKernel.K.«otherStateIncome».name).toOption.isSome then pos (TaxKernel.K.«otherStateIncome».int h)
          else if (h.getObjVal? TaxKernel.K.«otherStateSourceIncome».name).toOption.isSome then pos (TaxKernel.K.«otherStateSourceIncome».int h) else r.stAgi
        [("input", pos (TaxKernel.K.«otherStateTaxPaid».int h), inc)]
      else
        others.filterMap (fun e =>
          if e.1 == st then none else
          let t := isum ((engineNonresCharges e.1 e.2 g).map (fun c => c.due))
          if t ≤ 0 then none else some (e.1, t, nonresSource e.2 e.1 g))
    let cr := min r.taxLeft (isum (parts.map (fun x => min x.2.1 (lim x.2.2))))
    if cr ≤ 0 then [] else
    [flatCharge .pit s!"{p.stateName} credit for income tax paid to another state" (0 - cr) (level := .state)
      (base := isum (parts.map (fun x => x.2.2)))
      (statute := s!"{p.stateName} resident credit for income tax paid to another state, tax year 2026 ({p.cites}); parameter engine StateEngine26: tax after nonrefundable credits {r.taxLeft}, state income {r.stAgi}; per state (state, tax, income): " ++ ", ".intercalate (parts.map (fun x => s!"{x.1} {x.2.1} {x.2.2}")))]

/-- A part-year or nonresident fact on a filer: `departureDate`, `arrivalDate`, `yearsSinceArrival` = 0, or
`resident`/`taxResident` false. The engine has no state-source allocation input, so it keeps the resident computation
(all income treated as earned while resident in the state) and says so; it never drops the tax. -/
def partYearFact (g : CanonGlobal) : Bool :=
  (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).any (fun a =>
    (match a.getObjVal? TaxKernel.K.«departureDate».name with | .ok _ => true | _ => false)
    || (match a.getObjVal? TaxKernel.K.«arrivalDate».name with | .ok _ => true | _ => false)
    || (match a.getObjVal? TaxKernel.K.«yearsSinceArrival».name with | .ok _ => TaxKernel.K.«yearsSinceArrival».int a == 0 | _ => false)
    || !(TaxKernel.K.«resident».bool a true) || !(TaxKernel.K.«taxResident».bool a true))

def engineNotes (p : StateParams) (g : CanonGlobal) : List String :=
  if g.year != 2026 then [] else
  (if p.notModelled.isEmpty then [] else
    [s!"1100 grade C: {p.stateName} 2026 income tax is computed by the parameter engine (UsGlobal/StateEngine26.lean); not modelled: " ++ "; ".intercalate p.notModelled])
  ++ (if partYearFact g && (partYearSource p g).isNone then
    [s!"1100 grade C: {p.stateName} 2026 part-year/nonresident filer: the state-source allocation (income earned while resident or from sources in the state, and any proration of deductions and exemptions) is not modelled; the tax is computed as for a full-year resident on all the income"]
    else [])

end UsGlobal.StateEngine26
