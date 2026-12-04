import UsGlobal.StatePitUsb2c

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

structure Credit26 where
  name : String
  kind : String                     -- per_dependent | per_person | pct_federal_eitc | pct_eitc_2020 | pct_federal_cdcc | flat | table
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

structure StateParams where
  state : String
  stateName : String
  start : String                    -- federal_agi | federal_taxable_income | gross_income
  addMuni : Bool := false
  brSingle : List (Int × Int) := []   -- (upper bound of taxable income, marginal rate in bp)
  brMfj : List (Int × Int) := []
  brHoh : List (Int × Int) := []
  brMfs : List (Int × Int) := []
  flat : Bool := false
  flatBp : Int := 0
  stdRule : String := "amounts"     -- amounts | federal | none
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
  ssRule : String := "federal"      -- full | federal | agi_below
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
  penLessSs : String := ""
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
  marriage : String := "joint"      -- joint | separate_combined | combined_divisible | mfj_double_single
  -- nonresident tax on state-source income: "" (none modelled), "ratio_before_credits" (tax as if a resident times
  -- state-source income / state income, credits not given), "ratio_after_credits" (tax as if a resident after the
  -- nonrefundable credits, times the same fraction) or "ratio_after_exemption_credit" (after the exemption credit only); `nonresReciprocal`: states whose residents' wages are not taxed
  nonres : String := ""
  nonresReciprocal : List String := []
  -- resident credit for income tax paid to another state: "" (none), "ratio_tax_left" (min of the other state's tax and
  -- the tax after nonrefundable credits times other-state income / state income; "ratio_tax_left_taxable": the
  -- same over taxable income); `otherCreditInputs`: also price the
  -- inputs `otherStateTaxPaid` / `otherStateIncome` here (false where another module already does)
  otherCredit : String := ""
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

structure Eng where
  filing : String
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

def schedule (p : StateParams) (filing : String) : List (Int × Int) :=
  let b := if filing == "mfj" then p.brMfj else if filing == "hoh" then p.brHoh else if filing == "mfs" then p.brMfs else p.brSingle
  if b.isEmpty then p.brSingle else b

/-- Ark. Code 26-51-201 (a) (4) (B)-(C) as amended by Act 1 of 2026 (1st Ex. Sess.), tax years from 1 Jan 2026: net income
above $94,700 is taxed "From $0 to $4,700: 2%", "From $4,701 and above: 3.7%", less a bracket adjustment of $290 for
$94,701-$94,800 falling by $10 each $100 to $10 for $97,501-$97,600. Dollars x bp, as `bracketBp`. -/
def arHighBp (x : Int) : Int :=
  let base := 4700 * 200 + pos (x - 4700) * 370
  let adj := if x ≤ 97600 then (290 - 10 * ((x - 94701) / 100)) * 10000 else 0
  base - adj

def taxBp (p : StateParams) (filing : String) (x : Int) : Int :=
  if p.flat then pos x * p.flatBp
  else if p.state == "AR" && x > 94700 then arHighBp x
  else bracketBp (schedule p filing) (pos x)

def engineCompute (p : StateParams) (g : CanonGlobal) : Option Eng := do
  guard (g.year == 2026)
  let h := hr g
  let f ← fed26? g g.raw
  let fNoSs ← fed26? g (zeroKeys ["socialSecurity"] g.raw)
  let married := g.household.married
  let adults := g.household.adults
  let filers := if married then adults.take 2 else adults.take 1
  let kids := g.household.children
  let rawFs := (strField h "filingStatus").toLower
  -- K.S.A. 79-32,110(a)(1)-(2), 79-32,119(c)(2),(d), 79-32,121(a)(1)-(2),(b)(1) (2026):
  -- honor explicit filingStatus when provided for KS; otherwise keep default inference.
  let filing :=
    if p.state == "KS" && rawFs != "" then
      if rawFs == "headofhousehold" || rawFs == "hoh" then "hoh"
      else if rawFs == "marriedfilingseparately" || rawFs == "mfs" then "mfs"
      else if rawFs == "marriedfilingjointly" || rawFs == "mfj" then "mfj"
      else "single"
    else if married then "mfj" else if adults.length == 1 && kids.any (fun c => c.age < 19) then "hoh" else "single"
  let isMfj := if p.state == "KS" then filing == "mfj" else married
  let isMarriedStd := if p.state == "KS" then filing == "mfj" || filing == "mfs" else married
  let ra := routedAdd g
  -- starting figure
  let earnedOf := fun (a : Adult) => a.wages + a.selfEmployment + a.pension
  let retInc := pos (intField h "retirementIncome")
  -- IRA distributions of each filer as in the federal model (26 U.S.C. 408(d)(1)): own distributions, the taxable part
  -- of a conversion, inherited-IRA distributions
  let rawAd := arr (h.getObjValD "adults")
  let xOf := fun (i : Nat) => (rawAd.drop i).head?.map Compare.Extra.parseAdultX
  let iraOwnOf := fun (i : Nat) => ((xOf i).map (fun x => pos x.iraDistributions)).getD 0
  let iraOf := fun (i : Nat) => ((xOf i).map (fun x => pos x.iraDistributions + Compare.Extra.conversionTaxable x
    + pos x.inheritedIraDistribution)).getD 0
  let iraTot := isum ((List.range filers.length).map iraOf)
  let grossInc := isum (filers.map earnedOf) + iraTot + retInc + g.household.interest + g.household.dividends
    + g.household.capitalGains + g.household.rentalIncome + ra.interest + ra.dividends + ra.capitalGains + ra.rentalIncome
  let start0 := if p.start == "federal_taxable_income" then f.ti else if p.start == "gross_income" then grossInc else f.agi
  let ssIncl := if p.start == "gross_income" then 0 else pos (f.agi - fNoSs.agi)
  let ssBelow := if filing == "mfj" then p.ssBelowMfj else p.ssBelowSingle
  let ssEx := if p.ssRule == "full" then ssIncl else if p.ssRule == "agi_below" && f.agi < ssBelow then ssIncl else 0
  -- additions and exclusions
  let addMuni := if p.addMuni then pos (intField h "otherStateMuniInterest") + pos (intField h "municipalBondInterestOutOfState") else 0
  let interest := pos (g.household.interest + ra.interest)
  let usEx := if p.usOblig then min (pos (intField h "usBondInterest") + pos (intField h "usTreasuryInterest")) interest else 0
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
  let penEx :=
    if !p.penHas then 0
    else if p.penPerPerson then isum (idx.map (fun i => if eligible i then
        (if p.state == "KY" then
          -- KRS 141.019(1)(g), Schedule P: pre-1998 federal/KY state/local govt service 100% exempt,
          -- post-1997 retirement distributions excluded up to $31,110 per person
          let prePct := min 100 (pos (UsGlobal.StatePitB3.adultKey h i "kyPre1998GovPensionPct"))
          let preAmt := pos (UsGlobal.StatePitB3.adultKey h i "kyPre1998GovPension")
          let preEx := max (divR .halfUp (pensionOf i * prePct) 100) preAmt
          if preEx > 0 then min (pensionOf i) (preEx + p.penMax) else capOf (pensionOf i)
         else if p.penLessSs == "gross" && p.penCapped && p.penPctTable.isEmpty then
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
  let ssEx := if p.ssRule == "age_tiers" then 0 else ssEx
  let penEx := if p.ssRule == "age_tiers" then tierEx else penEx
  -- S.C. Code § 12-6-1170(A)(1) (tax year 2026): up to $3,000 qualified retirement income deduction per original owner under age 65;
  -- at age 65+, the $10,000 (A)(1) deduction reduces the $15,000 (B) resident deduction dollar-for-dollar (modelled by exAge65 = 15000).
  let penEx :=
    if p.state == "SC" then
      isum (idx.map (fun i => if ageOf i < 65 then min 3000 (pensionOf i) else 0))
    else penEx
  let gain := pos (g.household.capitalGains + ra.capitalGains)
  let cgEx := divR .halfUp (gain * p.cgPct) BP
  let divEx := divR .halfUp (pos (g.household.dividends + ra.dividends) * p.divPct) BP
  let payDed := if p.payrollDedMax > 0 then
      isum (filers.map (fun a => min p.payrollDedMax (divR .halfUp (pos a.wages * 765) 10000))) else 0
  -- K.S.A. 79-32,117(b) (additions: out-of-state muni bond interest, state income tax deducted)
  -- and 79-32,117(c) (subtractions: federal/military pensions, 529/ABLE/FTHB $3k/$6k, adoption $6k/$12k, organ donor $5k)
  let ksAdd := if p.state == "KS" then
      pos (intField h "outOfStateMuniInterest") + pos (intField h "stateIncomeTaxDeductedInAgi")
    else 0
  let ksSub := if p.state == "KS" then
      let cap36 := if isMfj then 6000 else 3000
      let capAd := if isMfj then 12000 else 6000
      pos (intField h "federalPension") + pos (intField h "militaryPension")
        + min cap36 (pos (intField h "ks529Contribution"))
        + min cap36 (pos (intField h "ksAbleContribution"))
        + min cap36 (pos (intField h "ksFthbContribution"))
        + min capAd (pos (intField h "ksAdoptionExpenses"))
        + min 5000 (pos (intField h "ksOrganDonorExpenses"))
    else 0
  let stAgi :=
    if p.state == "KS" && (ksAdd > 0 || ksSub > 0) then
      pos (start0 + addMuni + ksAdd - ssEx - penEx - cgEx - divEx - usEx - payDed - ksSub)
    else start0 + addMuni - ssEx - penEx - cgEx - divEx - usEx - payDed
  -- standard or itemized deduction
  let n65 : Int := (filers.filter (fun a => a.age ≥ 65)).length
  let nBlind : Int := (idx.filter (fun i => adultBool h i "blind")).length
  let stdStartF := if filing == "mfj" then p.stdPhStartMfj else if filing == "hoh" then p.stdPhStartHoh else p.stdPhStartSingle
  let stdRangeF := if filing == "mfj" then p.stdPhRangeMfj else if filing == "hoh" then p.stdPhRangeHoh else p.stdPhRangeSingle
  let stdCut := fun (s : Int) =>
    if stdRangeF ≤ 0 || f.agi ≤ stdStartF then s
    else if f.agi - stdStartF ≥ stdRangeF then 0
    else
      let rnd := if p.stdPhRound > 0 then p.stdPhRound else 1
      s - (pos s * (f.agi - stdStartF) / stdRangeF) / rnd * rnd
  let stdAmt :=
    if p.start == "federal_taxable_income" then 0
    else if p.stdRule == "federal" then f.std
    else if p.stdRule == "none" then 0
    else (if !p.stdTable.isEmpty then
        (match p.stdTable.find? (fun r => stAgi < r.1) with
         | some r => if filing == "mfj" then r.2.2.1 else if filing == "hoh" then r.2.2.2.1
             else if filing == "mfs" then r.2.2.2.2 else r.2.1
         | none => 0)
      else stdCut (if filing == "mfj" then p.stdMfj else if filing == "hoh" then p.stdHoh else if p.state == "KS" && filing == "mfs" then p.stdMfs else p.stdSingle))
      + (if isMarriedStd then p.stdExtra65Mfj * n65 + p.stdExtraBlindMfj * nBlind
         else p.stdExtra65Single * n65 + p.stdExtraBlindSingle * nBlind)
  -- K.S.A. 79-32,120(a)(1)(B),(a)(5),(b) (2026): KS itemized deductions electable regardless of federal choice
  let ksItemSum := if p.state == "KS" then
      pos (intField h "charitableContributions") + pos (intField h "medicalExpenses")
        + pos (intField h "mortgageInterest") + pos (intField h "propertyTaxesPaid")
    else 0
  let itemAmt := if p.itemizedAllowed && p.start != "federal_taxable_income" then
      (if (h.getObjVal? "itemizedDeductions").toOption.isSome then pos (intField h "itemizedDeductions")
       else if p.state == "KS" && ksItemSum > 0 then ksItemSum
       else if p.itemizedFederal then pos f.itemized else 0)
    else 0
  let itemAmt := if p.itemizedLessStateTax then
      pos (itemAmt - min itemAmt (pos (intField h "stateIncomeTaxDeducted"))) else itemAmt
  -- 36 M.R.S. § 5125(4), (7) & 2026 MRS Deduction Phaseout Worksheet: Maine itemized deductions are capped at
  -- $37,100 (2026 indexed) excluding medical and dental expenses, then subject to the § 5124-C(2)/§ 5125(7) phaseout.
  let itemAmt :=
    if p.state == "ME" && itemAmt > 0 then
      let med := min itemAmt (pos (if (h.getObjVal? "medicalDeductions").toOption.isSome
        then intField h "medicalDeductions" else intField h "medicalExpenses"))
      stdCut (min (pos (itemAmt - med)) 37100 + med)
    else itemAmt
  let ded := max stdAmt itemAmt
  -- exemptions
  let nKids : Int := if p.state == "KS" && kids.isEmpty then pos (intField h "dependents") else kids.length
  let exOwn := if filing == "hoh" && p.exTaxpayerHoh ≥ 0 then p.exTaxpayerHoh else p.exTaxpayer
  -- KRS 141.020(3)(a)8: $20 nonrefundable personal credit for Kentucky National Guard members
  let kyGuard : Int :=
    if p.state != "KY" then 0 else
    let nAd : Int := (idx.filter (fun i => adultBool h i "kyNationalGuard")).length
    if nAd > 0 then 20 * nAd else if boolField h "kyNationalGuard" false then 20 else 0
  -- K.S.A. 79-32,121(a)(4) ($2,320 newborn/stillbirth) and (b)(2) ($2,320 100% disabled veteran)
  let ksExtraEx : Int :=
    if p.state != "KS" then 0 else
    let nb := if (h.getObjVal? "newbornCount").toOption.isSome then pos (intField h "newbornCount")
      else if boolField h "newborn" false || boolField h "stillbirth" false then 1 else 0
    let dv := if boolField h "disabledVeteran100" false then 1 else 0
    2320 * (nb + dv)
  let exRaw := exOwn + (if isMfj then p.exSpouse else 0) + p.exDependent * nKids + p.exAge65 * n65 + p.exBlind * nBlind + kyGuard + ksExtraEx
  let phStart := if filing == "mfj" then p.phStartMfj else if filing == "hoh" && p.phStartHoh ≥ 0 then p.phStartHoh else p.phStartSingle
  let phRed := if p.phPer > 0 && p.phStep > 0 && stAgi > phStart then p.phPer * ceilDiv (stAgi - phStart) p.phStep else 0
  let exTot := pos (exRaw - phRed)
  let exDed := if p.exCredit then 0 else exTot
  -- S.C. Code § 12-6-4910(1) (2026 Act 110 § 4, effective for tax years beginning after 2025):
  -- resident filing threshold is base SCIAD (§ 12-6-1140(15)(a)) plus age-65+ deduction (§ 12-6-1170(B)).
  let scBaseSciad := if filing == "mfj" then p.stdMfj else if filing == "hoh" then p.stdHoh else p.stdSingle
  let scBelowFilingThreshold := p.state == "SC" && !(boolField h "nonresident" false)
    && pos (start0 + addMuni - ssEx - usEx) ≤ scBaseSciad + p.exAge65 * n65
  let taxable := if scBelowFilingThreshold then 0 else pos (stAgi - ded - exDed)
  -- tax
  let gross :=
    if married && p.marriage == "separate_combined" && filers.length == 2 then
      let a0 := adults.headD default
      let a1 := (adults.drop 1).headD default
      let e0 := pos (earnedOf a0)
      let e1 := pos (earnedOf a1)
      let b0 := if e0 + e1 > 0 then divR .halfUp (stAgi * e0) (e0 + e1) else divR .halfUp stAgi 2
      let b1 := stAgi - b0
      let sd := if p.stdRule == "federal" then divR .halfUp f.std 2
        else if p.stdRule == "none" || p.start == "federal_taxable_income" then 0
        else (if p.stdMfs > 0 then p.stdMfs else p.stdSingle)
      let sdx := fun (i : Nat) (a : Adult) => if p.stdRule != "amounts" || p.start == "federal_taxable_income" then 0
        else (if a.age ≥ 65 then p.stdExtra65Mfj else 0) + (if adultBool h i "blind" then p.stdExtraBlindMfj else 0)
      let hi0 := e0 ≥ e1
      let own := fun (a : Adult) => p.exTaxpayer + (if a.age ≥ 65 then p.exAge65 else 0)
      let x0 := if p.exCredit then 0 else own a0 + (if hi0 then p.exDependent * nKids else 0)
      let x1 := if p.exCredit then 0 else own a1 + (if hi0 then 0 else p.exDependent * nKids)
      divR .halfUp (taxBp p "mfs" (b0 - sd - sdx 0 a0 - x0) + taxBp p "mfs" (b1 - sd - sdx 1 a1 - x1)) BP
    else if married && p.marriage == "combined_divisible" && filers.length == 2 then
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
      let ks : List Int := 0 :: (schedule p "mfs").map (fun b => b.1)
      let cands : List Int := [0, allw] ++ ks.map (fun k => b0 - k) ++ ks.map (fun k => allw - b1 + k)
      let cands := cands.map (fun a => max 0 (min allw a))
      let tOf := fun (a : Int) => taxBp p "mfs" (b0 - a) + taxBp p "mfs" (b1 - (allw - a))
      let best := cands.foldl (fun m a => min m (tOf a)) (tOf 0)
      divR .halfUp (min best (taxBp p "mfj" taxable)) BP
    else if married && p.marriage == "mfj_double_single" then
      divR .halfUp (2 * taxBp p "single" (taxable / 2)) BP
    else divR .halfUp (taxBp p filing taxable) BP
  -- credits in order: the exemption credit first
  -- 26 U.S.C. 21 (2026 percentages, OBBBA): the federal child and dependent care credit before the 26 limit,
  -- from the household's care expenses, for credits stated as a percentage of the federal credit
  let kids13 := (kids.filter (fun c => c.age < 13)).length
  let eh := (filers.head?.map (fun a => a.wages + a.selfEmployment)).getD 0
  let es := ((filers.drop 1).head?.map (fun a => a.wages + a.selfEmployment)).getD 0
  let fFiling : TaxCode.Individual.Filing := if married then .mfj else if filing == "hoh" then .hoh else .single
  let fedCdcc := TaxCode.Individual.D.cdcc2026 fFiling kids13 (UsGlobal.StatePitB.hhAdultSum h "childCareExpenses") 0 eh es f.agi
  -- step tables by state AGI (rows: bound, single, mfj, hoh, mfs; "more than / less than or equal to" bands)
  let pick := fun (rows : List (Int × Int × Int × Int × Int)) =>
    match rows.find? (fun r => stAgi ≤ r.1) with
    | some r => if filing == "mfj" then r.2.2.1 else if filing == "hoh" then r.2.2.2.1
        else if filing == "mfs" then r.2.2.2.2 else r.2.1
    | none => 0
  let gross := gross + isum (p.addTables.map pick)
  let take := fun (rem c : Int) => min (pos rem) (pos c)
  let pctT := if p.pctTaxTable.isEmpty then 0 else divR .halfUp (gross * pick p.pctTaxTable) BP
  let ex0 := (if p.exCredit then take gross exTot else 0) + take (gross - (if p.exCredit then take gross exTot else 0)) pctT
  let step := fun (acc : Int × Int) (c : Credit26) =>   -- (tax left, credit applied)
    let amt : Int :=
      if c.kind == "per_dependent" then
        let ks := if c.ageUnder > 0 then kids.filter (fun k => k.age < c.ageUnder) else kids
        let n : Int := if c.maxKids > 0 then min c.maxKids (ks.length : Int) else (ks.length : Int)
        let nY : Int := if c.youngUnder > 0 then min n ((ks.filter (fun k => k.age < c.youngUnder)).length : Int) else 0
        let raw := c.amount * (n - nY) + c.youngAmount * nY
        let st := if filing == "mfj" then c.phStartMfj else if filing == "hoh" then c.phStartHoh else c.phStartSingle
        let red := if c.phPer > 0 && c.phStep > 0 && stAgi > st then c.phPer * ceilDiv (stAgi - st) c.phStep else 0
        pos (raw - red)
      else if c.kind == "per_person" then c.amount * filers.length
      else if c.kind == "pct_federal_eitc" then
        let rate : Int :=
          if c.pctByKids.isEmpty then (if nKids ≤ 0 && c.pctNoKids > 0 then c.pctNoKids else c.pctBp)
          else if nKids ≤ 0 then 0
          else (c.pctByKids.drop (min (nKids.toNat - 1) (c.pctByKids.length - 1))).headD 0
        let b := divR .halfUp (f.eitc * rate) BP
        let b := if c.cap > 0 then min c.cap b else b
        b + (if b > 0 && kids.any (fun k => k.age < 19) then c.plusIfChildren else 0)
      else if c.kind == "pct_eitc_2020" then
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
      else if c.kind == "pct_lower_earner" then
        if married && eh > 0 && es > 0 then divR .halfUp (min c.amount (min eh es) * c.pctBp) BP else 0
      else if c.kind == "pct_federal_cdcc" then
        let rate : Int :=
          if c.pctRows.isEmpty then c.pctBp
          else match c.pctRows.find? (fun r => stAgi < r.1) with
            | some r => r.2
            | none => 0
        divR .halfUp ((if c.fedLimited then min fedCdcc (pos f.taxBeforeCredits) else fedCdcc) * rate) BP
      else if c.kind == "flat" then c.amount
      else if c.kind == "table" then
        let nKids : Int := if c.ageUnder > 0 then (kids.filter (fun k => k.age < c.ageUnder)).length else 1
        match c.rows.find? (fun r => (if c.tableOnFedAgi then f.agi else stAgi) ≤ r.1) with
        | some r => nKids * (if filing == "mfj" then r.2.2 else r.2.1)
        | none => 0
      else 0
    if c.refundable then (acc.1, acc.2 + pos amt) else (acc.1 - take acc.1 amt, acc.2 + take acc.1 amt)
  -- KRS 141.066(1)-(3) & 2026 HHS Poverty Guidelines (91 FR 1797; KY TY2026 E-File Handbook Pub 1345):
  -- Family Size Tax Credit (nonrefundable, applied after KRS 141.020(3) personal credits per KRS 141.0205)
  let kyFstc : Int :=
    if p.state != "KY" then 0 else
    let fs := min 4 (filers.length + kids.length)
    let thr : Int := if fs ≤ 1 then 15960 else if fs == 2 then 21640 else if fs == 3 then 27320 else 33000
    let mgi : Int := if (h.getObjVal? "kyModifiedGrossIncome").toOption.isSome then pos (intField h "kyModifiedGrossIncome")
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
    if p.state != "KY" || filing == "mfs" then 0 else
    let fedEdu := pos (intField h "kyEduTuitionFedCredit") +
      isum (idx.map (fun i => pos (UsGlobal.StatePitB3.adultKey h i "fedAotc") + pos (UsGlobal.StatePitB3.adultKey h i "fedLlc")))
    take r.1 (divR .halfUp (fedEdu * 2500) BP)
  -- KRS 141.408(1)-(2)(d) (eff. Jun 27, 2019; 100% for tax years beginning on or after Jan 1, 2021):
  -- Nonrefundable, nontransferable income tax credit equal to 100% of ad valorem property tax timely paid
  -- on business inventory (KRS 132.020(1)(e) / KRS 132.099); applied after other nonrefundable credits per KRS 141.0205.
  let kyInvCr : Int :=
    if p.state != "KY" || !(boolField h "inventoryTaxTimelyPaid" true) then 0 else
    let paid := isum (idx.map (fun i =>
      pos (UsGlobal.StatePitB3.adultKey h i "inventoryPropertyTaxPaid") +
      pos (UsGlobal.StatePitB3.adultKey h i "kyInventoryPropertyTaxPaid")))
    take (pos (r.1 - kyEduCr)) paid
  -- KRS 141.209(3): Kentucky elective PTET 100% refundable owner credit (Form PTE K-1)
  let kyPtetCr : Int :=
    if p.state != "KY" then 0 else
    isum (idx.map (fun i => pos (UsGlobal.StatePitB3.adultKey h i "kyPtetCredit") + pos (UsGlobal.StatePitB3.adultKey h i "kyPtetTaxPaid")))
  pure { filing, fedAgi := f.agi, stAgi, deductions := ded, exemptions := exTot, taxable, gross, credit := r.2 + kyEduCr + kyInvCr + kyPtetCr, taxLeft := pos (r.1 - kyEduCr - kyInvCr), exCr := ex0 }

/-- A part-year filer (`arrivalDate` / `departureDate` on an adult of the return) with the state's part-year income
given as `<st>SourceIncome` / `<st>SourceWages` (income while resident plus state-source income while nonresident). -/
def partYearSource (p : StateParams) (g : CanonGlobal) : Option Int :=
  let h := hr g
  let lc := p.state.toLower
  let n := if g.household.married then 2 else 1
  let py := ((arr (h.getObjValD "adults")).take n).any (fun a =>
    (a.getObjVal? "arrivalDate").toOption.isSome || (a.getObjVal? "departureDate").toOption.isSome)
  if !p.partYear || p.nonres == "" || !py then none else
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
  if g.year == 2026 && p.state == "KS" && (strField (hr g) "entityType").toLower == "fiduciary" then
    let ti := pos (intField (hr g) "taxableIncome")
    let tax := divR .halfUp (taxBp p "single" ti) BP
    [charge .pit "Kansas fiduciary income tax" ti id (fun _ => tax) (level := .state)
      (statute := "K.S.A. 79-32,110(d) (tax year 2026): fiduciary income of estates and trusts taxed at single individual rates (5.2% up to $23,000; $1,196 plus 5.58% over $23,000)")]
  else if p.state == "SC" && g.year == 2026 && boolField (hr g) "nonresident" false then
    match engineCompute p g with
    | none => []
    | some r =>
      let h := hr g
      let scAgi :=
        if ["scSourceIncome", "scSourceWages"].any (fun k => (h.getObjVal? k).toOption.isSome) then
          pos (intField h "scSourceIncome") + pos (intField h "scSourceWages")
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
      let base := if p.nonres == "ratio_after_credits" then r.taxLeft
        else if p.nonres == "ratio_after_exemption_credit" then pos (r.gross - r.exCr) else r.gross
      let tax := divR .halfUp (pos base * s) r.stAgi
      [charge .pit s!"{p.stateName} income tax (part-year resident)" s (fun _ => r.taxable) (fun _ => tax) (level := .state)
        (statute := s!"{p.stateName} income tax of a resident for part of the year, tax year 2026 ({p.cites}); parameter engine StateEngine26, method {p.nonres}: tax as if a full-year resident {base} times income while resident plus state-source income {s} / state income {r.stAgi}; refundable credits not applied")]
    | none =>
    -- K.S.A. 79-32,110(b) (2026): nonresident tax equals resident tax times modified KS source income / KS AGI
    if g.year == 2026 && p.state == "KS" && !(boolField (hr g) "resident" true) then
      let h := hr g
      let ksSrc := pos (intField h "ksSourceIncome") + pos (intField h "ksSourceWages")
      if r.stAgi ≤ 0 || ksSrc ≤ 0 then [] else
      let s := min ksSrc r.stAgi
      let tax := divR .halfUp (pos r.gross * s) r.stAgi
      [charge .pit "Kansas income tax (nonresident)" s (fun _ => r.taxable) (fun _ => tax) (level := .state)
        (statute := s!"K.S.A. 79-32,110(b) (tax year 2026): nonresident tax equals resident tax ({r.gross}) times Kansas source income ({s}) / Kansas AGI ({r.stAgi})")]
    else
    [charge .pit s!"{p.stateName} income tax" r.stAgi (fun _ => r.taxable) (fun _ => r.gross)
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
  let recip := p.nonresReciprocal.contains (strField h "usState")
  if ks.any (fun k => (h.getObjVal? k).toOption.isSome) then
    pos (intField h (lc ++ "SourceIncome")) + (if recip then 0 else pos (intField h (lc ++ "SourceWages")))
  else
    let n := if g.household.married then 2 else 1
    isum (((arr (h.getObjValD "adults")).take n).map (fun a =>
      if strField a "wageState" == st then (if recip then 0 else pos (intField a "wages")) + pos (intField a "selfEmployment") else 0))

/-- The 2026 tax of a nonresident on state-source income (`nonres` method): the resident computation on all income,
then the tax (before credits, or after the nonrefundable credits) times state-source income over state income
(at most one). Refundable credits are not applied. -/
def engineNonresCharges (st : String) (p : StateParams) (g : CanonGlobal) : List Charge :=
  if g.year == 2026 && st == "SC" && strField (hr g) "usState" != "SC" then
    let src := nonresSource p "SC" g
    if src ≤ 0 then [] else scNonresCharge p g src
  else
  if g.year != 2026 || p.nonres == "" || strField (hr g) "usState" == st then [] else
  let src := nonresSource p st g
  if src ≤ 0 then [] else
  match engineCompute p g with
  | none => []
  | some r =>
    if r.stAgi ≤ 0 then [] else
    let s := min src r.stAgi
    let base := if p.nonres == "ratio_after_credits" then r.taxLeft
      else if p.nonres == "ratio_after_exemption_credit" then pos (r.gross - r.exCr) else r.gross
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
  let st := strField h "usState"
  if g.year != 2026 || p.otherCredit == "" || (partYearSource p g).isSome then [] else
  match engineCompute p g with
  | none => []
  | some r =>
    if r.stAgi ≤ 0 || r.taxLeft ≤ 0 then [] else
    -- denominator: state income, or taxable income for "ratio_tax_left_taxable"
    let den := if p.otherCredit == "ratio_tax_left_taxable" then r.taxable else r.stAgi
    let lim := fun (inc : Int) => if den ≤ 0 then 0 else divR .down (r.taxLeft * min (pos inc) den) den
    let given := (h.getObjVal? "otherStateTaxPaid").toOption.isSome
    let parts : List (String × Int × Int) :=
      if given then
        if !p.otherCreditInputs then [] else
        let inc := if (h.getObjVal? "otherStateIncome").toOption.isSome then pos (intField h "otherStateIncome")
          else if (h.getObjVal? "otherStateSourceIncome").toOption.isSome then pos (intField h "otherStateSourceIncome") else r.stAgi
        [("input", pos (intField h "otherStateTaxPaid"), inc)]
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
  (arr ((hr g).getObjValD "adults")).any (fun a =>
    (match a.getObjVal? "departureDate" with | .ok _ => true | _ => false)
    || (match a.getObjVal? "arrivalDate" with | .ok _ => true | _ => false)
    || (match a.getObjVal? "yearsSinceArrival" with | .ok _ => intField a "yearsSinceArrival" == 0 | _ => false)
    || !(boolField a "resident" true) || !(boolField a "taxResident" true))

def engineNotes (p : StateParams) (g : CanonGlobal) : List String :=
  if g.year != 2026 then [] else
  (if p.notModelled.isEmpty then [] else
    [s!"1100 incomplete: {p.stateName} 2026 income tax is computed by the parameter engine (UsGlobal/StateEngine26.lean); not modelled: " ++ "; ".intercalate p.notModelled])
  ++ (if partYearFact g && (partYearSource p g).isNone then
    [s!"1100 incomplete: {p.stateName} 2026 part-year/nonresident filer: the state-source allocation (income earned while resident or from sources in the state, and any proration of deductions and exemptions) is not modelled; the tax is computed as for a full-year resident on all the income"]
    else [])

end UsGlobal.StateEngine26
