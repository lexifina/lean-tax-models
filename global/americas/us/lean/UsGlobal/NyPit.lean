import UsGlobal.Pit
import UsGlobal.Y2026.Pit.Compare.Us
import UsGlobal.IncomePaymentFacts

/-!
# New York State personal income tax, tax years 2025 and 2026

Called from `UsGlobal.States.statePit` for household `usState` "NY". Base: the household's income as in
`UsGlobal.States.gross` (federal adjusted gross income less the § 612 (c) subtractions for social security and pensions, `nySubtractions`). Statute text: Tax Law
art. 22 as consolidated by the New York State Senate (record of 2026-10-30, in force 2026-01-01).

Optional household keys (absent: resident, no credit):
| key | provision |
|---|---|
| `filingStatus` "MFS", `claimedAsDependent` | §§ 601 (d), 614 (d), (e) |
| `nyResident` false (or `resident` false) with `nySourceIncome` (or `nySourceWages`) | § 601 (e) (tax as a resident times NY-source income over federal AGI) |
| `otherStateTaxPaid`, `otherStateIncome` | § 620 (a), (b) (resident credit, at most NY tax × other-state income / NY AGI) |
-/

namespace UsGlobal.NyPit
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def hr (g : CanonGlobal) : Json := g.household.raw

def arrJ (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

def setK (o : Json) (k : String) (v : Json) : Json := match o with
  | .obj m => .obj (m.insert k v)
  | _ => o

/-- The input with every adult's `socialSecurity` set to zero (household line or a `household` wrapper). -/
def zeroSs (j : Json) : Json :=
  let f := fun (o : Json) => match o.getObjVal? "adults" with
    | .ok (.arr a) => setK o "adults" (Json.arr (a.map fun ad =>
        if (ad.getObjVal? "socialSecurity").toOption.isSome then setK ad "socialSecurity" (toJson (0 : Nat)) else ad))
    | _ => o
  match j.getObjVal? "household" with
  | .ok hh => setK j "household" (f hh)
  | _ => f j

/-- Federal adjusted gross income of the input (the federal model, with routed capital income). -/
def fedAgi? (g : CanonGlobal) (raw : Json) : Option Int :=
  let a := routedAdd g
  if g.year == 2026 then
    match Compare26.parseCanon raw with
    | .error _ => none
    | .ok c =>
      let c := { c with
        interest := c.interest + a.interest
        dividends := c.dividends + a.dividends
        capitalGains := c.capitalGains + a.capitalGains
        rentalIncome := c.rentalIncome + a.rentalIncome }
      some (Compare26.Us.compute c).agi
  else if g.year == 2025 then
    match Compare.parseCanon raw with
    | .error _ => none
    | .ok c =>
      let c := { c with
        interest := c.interest + a.interest
        dividends := c.dividends + a.dividends
        capitalGains := c.capitalGains + a.capitalGains
        rentalIncome := c.rentalIncome + a.rentalIncome }
      some (Compare.Us.compute c).agi
  else none

/-- Federal earned income credit of the input (IRC § 32, the federal model), as for `fedAgi?`. -/
def fedEitc? (g : CanonGlobal) (raw : Json) : Option Int :=
  let a := routedAdd g
  if g.year == 2026 then
    match Compare26.parseCanon raw with
    | .error _ => none
    | .ok c =>
      let c := { c with
        interest := c.interest + a.interest
        dividends := c.dividends + a.dividends
        capitalGains := c.capitalGains + a.capitalGains
        rentalIncome := c.rentalIncome + a.rentalIncome }
      some (Compare26.Us.compute c).eitc
  else if g.year == 2025 then
    match Compare.parseCanon raw with
    | .error _ => none
    | .ok c =>
      let c := { c with
        interest := c.interest + a.interest
        dividends := c.dividends + a.dividends
        capitalGains := c.capitalGains + a.capitalGains
        rentalIncome := c.rentalIncome + a.rentalIncome }
      some (Compare.Us.compute c).eitc
  else none

/-- § 612 (c) subtractions modelled. Source: NYS DTF, Instructions for Form IT-201 (2025), lines 26, 27, 29
(tax.ny.gov/pdf/current_forms/it/it201i.pdf, fetched 2026-11-30, sha256 eb05a8ea...de76); statute § 612 (c) (3) (i),
(c) (3-a), (c) (3) (ii). Line 27: "Taxable amount of Social Security benefits" (the amount in federal AGI). Line 26:
pensions of New York State and local governments and the federal government (adult key `nyGovPension`, at most the
adult's pension). Line 29: "If Yes, and you were 59½ before January 1, 2025, enter the qualifying pension and annuity
income included in your ... federal adjusted gross income, but not more than $20,000"; "you and your spouse can each
subtract up to $20,000 of your own pension and annuity income. However, neither of you can claim any unused part of your
spouse's exclusion." Qualifying: pensions and IRA distributions. The $20,000 is a fixed statutory amount (not indexed),
read for 2026 from the 2025 instructions (2026 instructions not yet published). Age: an adult aged 61 or more at the end
of the year (59½ before 1 January of the year); an adult of 60 who became 59½ during the year (partial amount) is not
modelled and gets no exclusion. -/
def nySubtractions (g : CanonGlobal) (agi : Int) : Int :=
  let h := hr g
  let fedNoSs : Int := (fedAgi? g (zeroSs g.raw)).getD agi
  let taxSs : Int := min (pos (agi - fedNoSs)) (pos agi)
  let filers := (arrJ (h.getObjValD "adults")).take (if g.household.married then 2 else 1)
  let per := fun (a : Json) =>
    let pen := pos (intField a "pension")
    let gov := min (pos (intField a "nyGovPension")) pen
    let qual := pen - gov + pos (intField a "iraDistributions")
    gov + (if intField a "age" 40 ≥ 61 then min 20000 qual else 0)
  taxSs + isum (filers.map per)

/-- A statutory table: rows (over, tax at that point, rate in basis points on the excess). -/
def tbl (rows : List (Int × Int × Int)) (ti : Int) : Int :=
  let r := (rows.filter (fun (lo, _, _) => lo ≤ ti)).getLastD (0, 0, 0)
  r.2.1 + divR .down ((ti - r.1) * r.2.2) BP

/-- § 601 (a) (joint), (b) (head of household), (c) (single and separate) as the statute states each step ("$600 plus
5.50% of excess over $13,900"): 2025 = (vi) ("beginning in two thousand twenty-three and before two thousand
twenty-six"); 2026 = (vii) ("after two thousand twenty-five and before two thousand twenty-seven"). Separate returns use
(c) (§ 601 (d)). -/
def nyTax (y : Nat) (status : String) (ti : Int) : Int :=
  let rows : List (Int × Int × Int) :=
    if status == "MFJ" then
      if y ≥ 2026 then [(0, 0, 390), (17150, 669, 440), (23600, 953, 515), (27900, 1174, 540), (161550, 8391, 590),
        (323200, 17928, 685), (2155350, 143430, 965), (5000000, 417939, 1030), (25000000, 2477939, 1090)]
      else [(0, 0, 400), (17150, 686, 450), (23600, 976, 525), (27900, 1202, 550), (161550, 8553, 600),
        (323200, 18252, 685), (2155350, 143754, 965), (5000000, 418263, 1030), (25000000, 2478263, 1090)]
    else if status == "HOH" then
      if y ≥ 2026 then [(0, 0, 390), (12800, 499, 440), (17650, 712, 515), (20900, 879, 540), (107650, 5564, 590),
        (269300, 15101, 685), (1616450, 107381, 965), (5000000, 433894, 1030), (25000000, 2493894, 1090)]
      else [(0, 0, 400), (12800, 512, 450), (17650, 730, 525), (20900, 901, 550), (107650, 5672, 600),
        (269300, 15371, 685), (1616450, 107651, 965), (5000000, 434163, 1030), (25000000, 2494163, 1090)]
    else
      if y ≥ 2026 then [(0, 0, 390), (8500, 332, 440), (11700, 473, 515), (13900, 586, 540), (80650, 4191, 590),
        (215400, 12141, 685), (1077550, 71198, 965), (5000000, 449714, 1030), (25000000, 2509714, 1090)]
      else [(0, 0, 400), (8500, 340, 450), (11700, 484, 525), (13900, 600, 550), (80650, 4271, 600),
        (215400, 12356, 685), (1077550, 71413, 965), (5000000, 449929, 1030), (25000000, 2509929, 1090)]
  tbl rows (pos ti)

/-- § 601 (d-1) supplemental tax (recapture of the benefit of the lower rates) for New York AGI over $107,650, as the
Department computes it in its tax computation worksheets: 2025 from IT-201-I (2025), "Tax computation—New York adjusted
gross income of more than $107,650" (tax.ny.gov, page updated 10 Sep 2026, sha256 b7bc5397…); 2026 from IT-2105-I
(2026) worksheets 1-16 (tax.ny.gov/pdf/current_forms/it/it2105i.pdf, sha256 c5476fba…).Rows: (bracket edge, "Recapture Base amount", "Incremental
Benefit amount"); the first step is "Multiply line 2 by 5.40% [MFJ 2026; 5.5% 2025; 5.90% / 6% single and HOH]
(Stop: If the line 1 amount is $157,650 or more, skip lines 4 through 8 ...)", "Divide line 6 by $50,000 and round the
result to the fourth decimal place"; above $25,000,000 "Multiply line 1 by 10.9%". -/
def nyRecaptureTax (y : Nat) (status : String) (nyAgi ti : Int) : Int :=
  let table := nyTax y status ti
  if nyAgi ≤ 107650 then table else
  if nyAgi > 25000000 then divR .down (pos ti * 1090) BP else
  let new26 := y ≥ 2026
  let (flatTop, flatBp, rows) : Int × Int × List (Int × Int × Int) :=
    if status == "MFJ" then
      (161550, if new26 then 540 else 550,
        if new26 then [(161550, 333, 807), (323200, 1140, 3071), (2155350, 4211, 60350), (5000000, 64561, 32500)]
        else [(161550, 333, 807), (323200, 1140, 2747), (2155350, 3887, 60350), (5000000, 64237, 32500)])
    else if status == "HOH" then
      (269300, if new26 then 590 else 600,
        if new26 then [(269300, 787, 2559), (1616450, 3346, 45260), (5000000, 48606, 32500)]
        else [(269300, 787, 2289), (1616450, 3076, 45261), (5000000, 48337, 32500)])
    else
      (215400, if new26 then 590 else 600,
        if new26 then [(215400, 567, 2047), (1077550, 2614, 30172), (5000000, 32786, 32500)]
        else [(215400, 568, 1831), (1077550, 2399, 30172), (5000000, 32571, 32500)])
  -- line 7 / 8: fraction rounded to four decimals (in units of 1/10,000)
  let frac (excess : Int) : Int := min 10000 (divR .halfUp (pos excess * 10000) 50000)
  if ti ≤ flatTop then
    let flat := divR .down (pos ti * flatBp) BP
    if nyAgi ≥ 157650 then flat else table + divR .down ((flat - table) * frac (nyAgi - 107650)) 10000
  else
    let r := (rows.filter (fun (lo, _, _) => lo < ti)).getLastD (flatTop, 0, 0)
    table + r.2.1 + divR .down (r.2.2 * frac (min 50000 (nyAgi - r.1))) 10000

/-- § 606 (b) (2) (A), (B): household credit by household gross income (federal AGI) and federal exemptions (§ 151 (b), (c)). -/
def householdCredit (joint : Bool) (nEx : Int) (hgi : Int) : Int :=
  let k := nEx - 1
  if !joint then
    if hgi ≤ 5000 then 75 else if hgi ≤ 6000 then 60 else if hgi ≤ 7000 then 50 else if hgi ≤ 20000 then 45
    else if hgi ≤ 25000 then 40 else if hgi ≤ 28000 then 20 else 0
  else
    if hgi ≤ 5000 then 90 + 15 * k else if hgi ≤ 6000 then 75 + 15 * k else if hgi ≤ 7000 then 65 + 15 * k
    else if hgi ≤ 20000 then 60 + 15 * k else if hgi ≤ 22000 then 60 + 10 * k else if hgi ≤ 25000 then 50 + 10 * k
    else if hgi ≤ 28000 then 40 + 5 * k else if hgi ≤ 32000 then 20 + 5 * k else 0

/-- IRC § 21 credit as § 606 (c) (1), (1-b) read it for 2025: 35 % less 1 point per $2,000 or fraction over $15,000 (not
below 20 %) of expenses up to $3,000 / $6,000 ($7,500 / $8,500 / $9,000 for three / four / five or more). -/
def fedCare2025 (agi expenses : Int) (nQual : Nat) (lowEarn : Int) : Int :=
  let pct := max 20 (35 - (pos (agi - 15000) + 1999) / 2000)
  let cap : Int := if nQual == 0 then 0 else if nQual == 1 then 3000 else if nQual == 2 then 6000
    else if nQual == 3 then 7500 else if nQual == 4 then 8500 else 9000
  divR .down (min (pos expenses) (min cap lowEarn) * pct) 100

/-- § 606 (c) (1), (1-a): applicable percentage in basis points of the federal credit (2025). -/
def nyCarePctBp (agi : Int) : Int :=
  let base : Int :=
    if agi < 40000 then 10000 + divR .down (1000 * min 15000 (40000 - agi)) 15000
    else 2000 + divR .down (8000 * min 15000 (pos (65000 - agi))) 15000
  let f : Int := if agi < 50000 then 10000 else if agi < 55000 then 11682 else if agi < 60000 then 12733
    else if agi < 65000 then 23220 else if agi < 150000 then 30000 else 10000
  divR .down (base * f) 10000

/-- Tax Law § 801 (a) (2), (3), (b) (2): MCTMT on an individual's net earnings from self-employment (IRC § 1402 (a), 92.35 %
of the profit) attributable to the MCTD: 2025 0.60 % in Bronx, Kings, New York, Queens, Richmond and 0.34 % in Dutchess,
Nassau, Orange, Putnam, Rockland, Suffolk, Westchester above $50,000; from 2026 zone one 0.60 %, zone two 0.34 % above
$150,000. Household `county` (or `city` "NYC") places all of the earnings in the district. -/
private def hasK (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false

/-- N.Y. Tax Law §§ 800(e), 801(a)(3): for TY 2026, explicit MCTD self-employment net earnings
(`netSelfEmploymentEarnings`, `solePropMctdEarnings`, `partnerMctdEarnings` with `activePartner`) use IRC § 1402(a)
net earnings without Social Security wage cap; active partners are included and passive limited partners excluded
under IRC § 1402(a)(13). Threshold is $150,000 (Zone 1: 0.60%, Zone 2: 0.34%). Existing adult-loop path is unchanged. -/
def mctmtCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  let c := strField h "county"
  let zone0 : Nat :=
    if strField h "city" == "NYC" || (["Bronx", "Kings", "New York", "Queens", "Richmond"] : List String).contains c then 1
    else if (["Dutchess", "Nassau", "Orange", "Putnam", "Rockland", "Suffolk", "Westchester"] : List String).contains c then 2
    else 0
  if g.year == 2026 && (hasK h "netSelfEmploymentEarnings" || hasK h "solePropMctdEarnings" || hasK h "partnerMctdEarnings") then
    let zone : Nat :=
      if intField h "mctdZone" == 1 then 1
      else if intField h "mctdZone" == 2 then 2
      else zone0
    let soleProp := pos (intField h "solePropMctdEarnings")
    let partner := if boolField h "activePartner" then pos (intField h "partnerMctdEarnings") else 0
    let directNe :=
      if hasK h "netSelfEmploymentEarnings" then
        if hasK h "activePartner" && !boolField h "activePartner" && !hasK h "solePropMctdEarnings" && !hasK h "partnerMctdEarnings" then 0
        else pos (intField h "netSelfEmploymentEarnings")
      else 0
    let ne := soleProp + partner + directNe
    if zone == 0 || ne ≤ 150000 then [] else
    let rate : Int := if zone == 1 then 60 else 34
    [charge .pit "New York MCTMT (self-employment)" ne id (fun b => divR .down (b * rate) BP) (level := .state)
      (statute := s!"N.Y. Tax Law §§ 800(e), 801(a)(3) ({rate} bp, zone {zone}, over $150,000; IRC § 1402(a) net earnings without SS cap, active partners included); TY {g.year}")]
  else
  let zone : Nat := zone0
  if zone == 0 then [] else
  let thr : Int := if g.year ≥ 2026 then 150000 else 50000
  let rate : Int := if zone == 1 then 60 else 34
  g.household.adults.zipIdx.filterMap fun (a, i) =>
    let ne := divR .down (pos a.selfEmployment * 9235) 10000
    if ne ≤ thr then none else
    some (charge .pit "New York MCTMT (self-employment)" ne id (fun b => divR .down (b * rate) BP) (event := s!"adult {i + 1}") (level := .state)
      (statute := s!"N.Y. Tax Law § 801 ({if g.year ≥ 2026 then "a) (3" else "a) (2"}) ({rate} bp, zone {zone}, over ${thr}), (b) (2) (per individual); net earnings 92.35 % of profit (IRC § 1402 (a))"))

/-- adults[] `iraDistributions` (taxable traditional IRA distributions, in federal AGI under IRC §§ 408 (d) (1), 72): Tax Law
§ 612 (a) starts from federal adjusted gross income; the caller's income sum does not carry this key (usbaws7, 30 Nov 2026). -/
def iraSum (g : CanonGlobal) : Int := isum ((arrJ ((hr g).getObjValD "adults")).map (fun a => pos (intField a "iraDistributions")))

def charges (g : CanonGlobal) (agi0 : Int) : List Charge :=
  let h := hr g
  -- § 612 (a): federal AGI includes the IRA distributions (§ 612 (c) (3-a) subtraction in `nySubtractions`)
  let agi := agi0 + iraSum g
  let hh := g.household
  let y := g.year
  let mfs : Bool := strField h "filingStatus" == "MFS" || (hh.married && hh.adults.length < 2)
  let status : String := if mfs then "MFS" else if hh.married then "MFJ" else if !hh.children.isEmpty then "HOH" else "S"
  -- § 614 (a)-(e) amounts adjusted under (f) (§ 601-a cost of living 2013-2017): 8,000 / 16,050 / 11,200 / 8,000; dependent 3,100
  let std : Int :=
    if boolField h "claimedAsDependent" then 3100
    else if status == "MFJ" then 16050 else if status == "HOH" then 11200 else 8000
  -- § 616 (a): $1,000 for each dependent (IRC § 151 (c))
  let exemp : Int := 1000 * hh.children.length
  -- § 612 (c): subtractions from federal AGI (see `nySubtractions`)
  let nyAgi : Int := pos (agi - nySubtractions g agi)
  let ti := pos (nyAgi - std - exemp)
  -- § 601 (d-1): supplemental tax (worksheets) on New York AGI over $107,650
  let regular := nyRecaptureTax y status nyAgi ti
  let tax := regular
  -- § 601 (e): nonresident
  let a0 := (match h.getObjValD "adults" with | Json.arr xs => xs.toList | _ => []).head?.getD Json.null
  let resident : Bool := boolField h "nyResident" (boolField h "resident" true) && !boolField h "nonresident"
    && (a0.getObjValD "resident") != Json.bool false && (a0.getObjValD "taxResident") != Json.bool false
  let wagesSe : Int := hh.adults.foldl (fun s p => s + p.wages + p.selfEmployment) 0
  let src : Int := intField h "nySourceIncome" (intField h "nySourceWages" wagesSe)
  let due : Int := if resident || agi ≤ 0 then tax else divR .down (tax * max 0 (min src agi)) agi
  -- § 620: resident credit for income tax of another state
  let ostInc : Int := min (pos (intField h "otherStateIncome" agi)) (pos agi)
  let ost : Int := if !resident || agi ≤ 0 then 0 else min (pos (intField h "otherStateTaxPaid")) (divR .down (due * ostInc) agi)
  let dep := boolField h "claimedAsDependent"
  -- § 606 (b): household credit (nonrefundable, after the § 620 credit); not for a dependent of another taxpayer
  let joint : Bool := status == "MFJ" || status == "HOH"
  let nEx : Int := (if status == "MFJ" then 2 else 1) + hh.children.length
  let hhCr : Int := if dep || !resident then 0 else
    let c := householdCredit (joint || status == "MFS") nEx agi
    if status == "MFS" then c / 2 else c
  let nonref : Int := min due (ost + hhCr)
  -- § 606 (c-1) (1-a): Empire State child credit 2025-2027 (refundable), reduced $16.50 per $1,000 of AGI over the threshold
  let escc0 : Int := isum (hh.children.map (fun c => if c.age ≤ 3 then 1000 else if c.age < 17 then (if y ≥ 2026 then 500 else 330) else 0))
  let esccThr : Int := if status == "MFJ" then 110000 else if status == "MFS" then 55000 else 75000
  let escc : Int := if !resident || y < 2025 || y > 2027 then 0
    else pos (escc0 - divR .down (pos (agi - esccThr) / 1000 * 1650) 100)
  -- § 606 (c) (1), (1-a), (1-b), (2): child care credit, refundable for residents (paragraph (1) is stated for years before 2026)
  let filers := if hh.married then hh.adults.take 2 else hh.adults.take 1
  let earns : List Int := filers.map (fun a => pos (a.wages + a.selfEmployment))
  let lowEarn : Int := earns.foldl min (earns.headD 0)
  let nQual : Nat := (hh.children.filter (fun c => c.age < 13)).length
  let care : Int := if !resident || y ≥ 2026 || status == "MFS" then 0
    else divR .down (fedCare2025 agi (intField h "childCareExpenses") nQual lowEarn * nyCarePctBp agi) 10000
  -- § 606 (d) (1): earned income credit, 30 % of the federal credit (IT-215 line 11 "rate 30% (.30)"), reduced by the
  -- household credit allowed (IT-215 lines 13-16: min(household credit, tax less § 620 credit)); refundable (§ 606 (d) (2))
  let fedE : Int := if !resident then 0 else pos ((fedEitc? g g.raw).getD 0)
  let nyEic : Int := if fedE = 0 then 0 else pos (divR .down (fedE * 30) 100 - min hhCr (pos (due - ost)))
  -- § 606 (e): real property tax credit (IT-214 2025; the figures are fixed in the statute): full-year resident, not a
  -- dependent, FAGI ≤ 18,000, property value ≤ 85,000, not public housing, average monthly adjusted rent ≤ 450;
  -- line 18 = 25 % of adjusted rent + real property taxes; no credit if FAGI × Table 1 rate ≥ line 18; Table A (65+) / B
  let fagi : Int := pos agi
  let rent : Int := pos (intField h "nyAdjustedRent" (intField h "rentPaid"))
  let rentMonths : Int := max 1 (intField h "rentMonths" 12)
  let rptLine18 : Int := divR .down (rent * 25) 100 + pos (intField h "propertyTaxPaid")
  let rptRate : Int := if fagi ≤ 3000 then 35 else if fagi ≤ 5000 then 40 else if fagi ≤ 7000 then 45
    else if fagi ≤ 9000 then 50 else if fagi ≤ 11000 then 55 else if fagi ≤ 14000 then 60 else 65
  let senior : Bool := filers.any (fun a => a.age ≥ 65) || hh.children.any (fun c => c.age ≥ 65)
  let rptAmt : Int := if senior then
      (if fagi ≤ 3000 then 375 else if fagi ≤ 5000 then 330 else if fagi ≤ 7000 then 300 else if fagi ≤ 9000 then 260
       else if fagi ≤ 11000 then 230 else if fagi ≤ 14000 then 200 else 150)
    else (if fagi ≤ 5000 then 75 else if fagi ≤ 9000 then 70 else if fagi ≤ 14000 then 60 else 50)
  let rptOk : Bool := resident && !dep && fagi ≤ 18000 && rptLine18 > 0
    && intField h "propertyValue" 0 ≤ 85000 && !boolField h "publicHousing"
    && divR .down rent rentMonths ≤ 450 && divR .down (fagi * rptRate) 1000 < rptLine18
  let rpt : Int := if rptOk then rptAmt else 0
  -- § 606 (t): college tuition credit (IT-272 2025), full-year residents, not a dependent; tuition per student capped at
  -- 10,000 (one student unless `nyTuitionByStudent` lists the amounts); under 5,000: lesser of the total and 200; else 4 %
  let tuitList : List Int := match h.getObjValD "nyTuitionByStudent" with
    | Json.arr xs => xs.toList.map (fun j => match j.getInt? with | .ok n => n | _ => 0)
    | _ => [pos (intField h "tuitionPaid")]
  let tuit : Int := isum (tuitList.map (fun t => min (pos t) 10000))
  let tuitCr : Int := if !resident || dep || tuit ≤ 0 then 0 else if tuit < 5000 then min tuit 200 else divR .down (tuit * 4) 100
  -- § 606 (d) (6): noncustodial parent EIC (IT-209 2025, Schedule A), in place of the § 606 (d) (1) credit when greater.
  -- Input flag `nyNoncustodialParent` stands for IT-209 lines 3-5 (parent of a child under 18 not living with the taxpayer,
  -- support order through a NYS support collection unit for half the year, support paid in full). Modelled: full-year
  -- resident, age 18 or older, investment income limit (IRC § 32 (i)); greater of 20 % of the federal EIC with one
  -- qualifying child (single phase-out, lines 18-24) and 2.5 × the federal EIC with no qualifying child (joint column for
  -- MFJ, lines 25-31), from the federal EIC tables of the year; not reduced by the household credit; refundable.
  let ncEarn : Int := isum earns
  let ncInv : Int := pos (intField h "interest") + pos (intField h "dividends") + pos (intField h "capitalGains")
  let ncLimit : Int := if y ≥ 2026 then TaxCode26.Individual.D.eicInvestmentLimit else TaxCode.Individual.D.eicInvestmentLimit
  let ncEic : Int :=
    if !resident || !boolField h "nyNoncustodialParent" || ncEarn ≤ 0 || ncInv > ncLimit
      || !(filers.all (fun a => a.age ≥ 18)) || (y != 2025 && y != 2026) then 0
    else
      let w : Nat → Bool → Int := fun k j => if y ≥ 2026 then TaxCode26.Individual.D.eicWorksheet k j ncEarn (pos agi)
        else TaxCode.Individual.D.eicWorksheet k j ncEarn (pos agi)
      max (divR .down (w 1 false * 20) 100) (divR .down (w 0 (status == "MFJ") * 25) 10)
  let eicUsed : Int := max nyEic ncEic
  [charge .pit "New York State personal income tax" agi (fun _ => ti) (fun _ => due) (credit := nonref + escc + care + eicUsed + rpt + tuitCr) (refundable := true) (level := .state)
    (statute := s!"N.Y. Tax Law § 601 (a)-(c) ({if y ≥ 2026 then "(vii), 2026" else "(vi), 2023-2025"} rates; {status}), § 601 (d-1) supplemental tax (IT-201-I 2025 / IT-2105-I 2026 worksheets), § 601 (e) (nonresidents), § 614 (standard deduction, (f) adjusted amounts), § 616 ($1,000 per dependent), § 620 (resident credit), § 606 (b) (household credit), (c) (child care, 2025), (c-1) (1-a) (Empire State child credit); § 612 (c) (3) (i), (3-a) and taxable social security subtracted (IT-201 lines 26, 27, 29), other § 612 modifications and § 606 (d) earned income credit (30 % of federal, less household credit; IT-215 2025), § 606 (e) real property tax credit (IT-214; heat-inclusion rent factors as input `nyAdjustedRent`, six-month residence not modelled) and (t) college tuition credit (IT-272; itemized-deduction alternative not modelled); (d) (6) noncustodial parent EIC (IT-209, input `nyNoncustodialParent`); STAR and other § 606 credits not modelled")] ++ mctmtCharges g

/-- Tax Law § 801 (a) (1): MCTMT on an employer's payroll expense in the MCTD, per calendar quarter, at one rate on the
whole quarterly payroll by its size. Quarters beginning before 1 July 2025 ((A) suburban counties, (B) New York City):
0.11 % over $312,500, 0.23 % over $375,000, 0.34 % / 0.60 % over $437,500. From 1 July 2025 ((C) zone one, (D) zone two
not local government): 0.055 %, 0.115 %, 0.60 % / 0.34 % over $437,500, 0.895 % / 0.635 % over $2,500,000. Company key
`nyMctmt`: `zone` (1 or 2) or `county`, and `quarterlyPayroll` (the same each quarter) or `quarters` (four amounts). -/
def mctmtEmployerRate (newRules : Bool) (zone : Nat) (q : Int) : Int :=
  -- in thousandths of a per cent (per 100,000)
  if q ≤ 312500 then 0
  else if q ≤ 375000 then (if newRules then 55 else 110)
  else if q ≤ 437500 then (if newRules then 115 else 230)
  else if !newRules || q ≤ 2500000 then (if zone == 1 then 600 else 340)
  else (if zone == 1 then 895 else 635)

/-- N.Y. Tax Law § 800(b): employers exempt from MCTMT include U.S. agencies/instrumentalities, UN,
interstate compact agencies, federally chartered credit unions, household employers on household wages,
eligible schools/BOCES/public and free association libraries, and Zone 2 local government employers
(eff. July 1, 2025). Zone 1 local government employers stay at 0.60% above $2,500,000. -/
private def mctmtExemptEmployerTypes : List String :=
  ["usAgency", "unitedNations", "un", "interstateCompact", "federalCreditUnion", "householdEmployer",
   "eligibleSchool", "publicSchoolDistrict", "boces", "publicLibrary", "freeAssociationLibrary",
   "eligibleLibrary", "localGovZone2"]

def mctmtEmployerCharges (g : CanonGlobal) : List Charge :=
  let c := g.raw.getObjValD "company"
  match c.getObjVal? "nyMctmt" with
  | .ok m =>
    let county := strField m "county"
    let y := g.year
    let zNum : Int := if hasK m "zone" then intField m "zone" else if y == 2026 then intField m "mctdZone" else 0
    let zone : Nat :=
      if zNum == 1 || (["Bronx", "Kings", "New York", "Queens", "Richmond"] : List String).contains county then 1
      else if zNum == 2 || (["Dutchess", "Nassau", "Orange", "Putnam", "Rockland", "Suffolk", "Westchester"] : List String).contains county then 2
      else 0
    if zone == 0 then [] else
    let empType := if y == 2026 then strField m "employerType" else ""
    let isLocalGov := (["localGov", "localGovernment"] : List String).contains empType
    let isExempt : Bool := y == 2026 && (boolField m "statutoryExemptEmployer"
      || mctmtExemptEmployerTypes.contains empType || (isLocalGov && zone == 2))
    if isExempt then
      [flatCharge .sscEmployer "New York MCTMT (employer payroll)" 0 (level := .state)
        (statute := s!"N.Y. Tax Law § 800(b) (exempt employer: {if empType == "" then "statutoryExemptEmployer" else empType}, zone {zone}); TY {y}")]
    else
    let localGovZ1 : Bool := y == 2026 && zone == 1 && (boolField m "localGovZone1" || isLocalGov || empType == "localGovZone1")
    let exemptPay : Int :=
      if y == 2026 then
        pos (intField m "usAgencyPayroll") + pos (intField m "unPayroll") +
        pos (intField m "interstateCompactPayroll") + pos (intField m "federalCreditUnionPayroll") +
        pos (intField m "householdWages") + pos (intField m "eligibleSchoolLibraryPayroll")
      else 0
    let qs : List Int := match m.getObjVal? "quarters" with
      | .ok (.arr a) => a.toList.map (fun j => match j with | .num n => numToInt n | _ => 0)
      | _ =>
        if y == 2026 && hasK m "quarter" then [pos (intField m "quarterlyPayroll")]
        else List.replicate 4 (pos (intField m "quarterlyPayroll"))
    let taxes : List Int := qs.zipIdx.map fun (q, i) =>
      let newRules : Bool := y ≥ 2026 || (y == 2025 && i ≥ 2)
      let adjQ : Int := pos (pos q - exemptPay)
      let r0 := mctmtEmployerRate newRules zone adjQ
      let r := if localGovZ1 then min r0 600 else r0
      divR .down (adjQ * r) 100000
    [flatCharge .sscEmployer "New York MCTMT (employer payroll)" (isum taxes) (level := .state)
      (statute := s!"N.Y. Tax Law § 801 (a) (1) ({if y ≥ 2026 then "(C)/(D)" else "(A)/(B) to June, (C)/(D) from July 2025"}), § 800(b), zone {zone}, quarterly payroll {qs}: tax {taxes}")]
  | _ => []

/-- Tax Law art. 24-A §§ 861, 862 (pass-through entity tax of an electing partnership or S corporation, taxable years from
2021: 6.85 % to $2,000,000; $137,000 + 9.65 % to $5,000,000; $426,500 + 10.30 % to $25,000,000; $2,486,500 + 10.90 %) and
art. 24-B §§ 868, 869 (city PTET of an electing city partnership or city resident S corporation that also elected under
art. 24-A: 3.876 % from 2022). Company key `nyPtet`: `elected` (a timely § 861 (c) election), `taxableIncome`,
`nycElected`, `nycTaxableIncome`. The owners' credits (§ 606 (kkk); NYC) are not on the company line. -/
def ptetCharges (g : CanonGlobal) : List Charge :=
  let c := g.raw.getObjValD "company"
  match c.getObjVal? "nyPtet" with
  | .ok m =>
    let elected := boolField m "elected"
    let ti := pos (intField m "taxableIncome")
    let st : Int :=
      if ti ≤ 2000000 then divR .down (ti * 685) BP
      else if ti ≤ 5000000 then 137000 + divR .down ((ti - 2000000) * 965) BP
      else if ti ≤ 25000000 then 426500 + divR .down ((ti - 5000000) * 1030) BP
      else 2486500 + divR .down ((ti - 25000000) * 1090) BP
    let city : Int := if elected && boolField m "nycElected" then divR .down (pos (intField m "nycTaxableIncome") * 3876) 100000 else 0
    (if !elected then [] else
      [flatCharge .cit "New York pass-through entity tax" st (level := .state)
        (statute := s!"N.Y. Tax Law §§ 861 (annual election), 862 (rates on pass-through entity taxable income {ti})")])
    ++ (if city == 0 then [] else
      [flatCharge .cit "New York City pass-through entity tax" city (level := .local)
        (statute := "N.Y. Tax Law §§ 868 (election with the art. 24-A election), 869 (3.876 %)")])
  | _ => []

/-- Tax Law art. 9-A § 210 (1): the tax is (A) for a C corporation the highest of (a) 6.5 % of the business income base
(7.25 % when the base exceeds $5,000,000, taxable years 2021-2029), (b) 0.1875 % of the business capital base (2021-2029;
nil for a small business, (f); at most $5,000,000) and (d) (1) (D) the fixed dollar minimum by New York receipts; (B) for a
New York S corporation the fixed dollar minimum of (d) (1) (A). § 209-B (1) (a): MTA surcharge, 30 % (from 2024) of the
tax before credits attributable to activity in the MCTD (S corporations excluded). Company key `ny9A`:
`businessIncomeBase`, `capitalBase` (both apportioned), `nyReceipts`, `sCorp`, `smallBusiness`, `mctdShareBp` (share of
the activity in the MCTD, in basis points; default 10,000 when `county` is in the district). Qualified manufacturers,
emerging technology companies and REIT/RIC tables are not modelled. -/
def fdmS (r : Int) : Int :=
  if r ≤ 100000 then 25 else if r ≤ 250000 then 50 else if r ≤ 500000 then 175 else if r ≤ 1000000 then 300
  else if r ≤ 5000000 then 1000 else if r ≤ 25000000 then 3000 else 4500

def fdmC (r : Int) : Int :=
  if r ≤ 100000 then 25 else if r ≤ 250000 then 75 else if r ≤ 500000 then 175 else if r ≤ 1000000 then 500
  else if r ≤ 5000000 then 1500 else if r ≤ 25000000 then 3500 else if r ≤ 50000000 then 5000
  else if r ≤ 100000000 then 10000 else if r ≤ 250000000 then 20000 else if r ≤ 500000000 then 50000
  else if r ≤ 1000000000 then 100000 else 200000

def art9aCharges (g : CanonGlobal) : List Charge :=
  let c := g.raw.getObjValD "company"
  match c.getObjVal? "ny9A" with
  | .ok m =>
    let y := g.year
    let rec' := pos (intField m "nyReceipts")
    let sCorp := boolField m "sCorp"
    let bib := pos (intField m "businessIncomeBase")
    let a : Int := divR .down (bib * (if bib > 5000000 && y ≥ 2021 && y ≤ 2029 then 725 else 650)) BP
    let b : Int := if boolField m "smallBusiness" || y ≥ 2030 then 0 else min 5000000 (divR .down (pos (intField m "capitalBase") * 1875) 1000000)
    let tax : Int := if sCorp then fdmS rec' else max a (max b (fdmC rec'))
    let county := strField m "county"
    let inMctd : Bool := (["Bronx", "Kings", "New York", "Queens", "Richmond", "Dutchess", "Nassau", "Orange", "Putnam",
      "Rockland", "Suffolk", "Westchester"] : List String).contains county
    let share : Int := intField m "mctdShareBp" (if inMctd then 10000 else 0)
    let mta : Int := if sCorp || y < 2024 then 0 else divR .down (tax * min 10000 (pos share) * 30) 1000000
    [flatCharge .cit "New York corporation franchise tax (art. 9-A)" tax (level := .state)
      (statute := s!"N.Y. Tax Law § 210 (1) {if sCorp then "(B), (d) (1) (A) (S corporation fixed dollar minimum)" else s!"(A): highest of (a) {a}, (b) {b}, (d) (1) (D) {fdmC rec'}"}; New York receipts {rec'}")]
    ++ (if mta == 0 then [] else
      [flatCharge .cit "New York MTA business tax surcharge (§ 209-B)" mta (level := .state)
        (statute := s!"N.Y. Tax Law § 209-B (1) (a): 30 % of the art. 9-A tax attributable to the MCTD ({share} bp)")])
  | _ => []

def companyCharges (g : CanonGlobal) : List Charge := mctmtEmployerCharges g ++ ptetCharges g ++ art9aCharges g

/-- Tax Law art. 31 real estate transfer taxes on a household's conveyance: purchases[] with `kind` "realEstate", `region`
"NY" or "NYC" (a city of one million or more), `amount` (consideration), `residential`, `nyRole` ("grantee", the default,
or "grantor"). § 1402 (a) (grantor): $2 for each $500 or fractional part when the consideration exceeds $500, plus (2)
$1.25 for each $500 in the city when residential consideration is $3,000,000 or more or other $2,000,000 or more.
§ 1402-a (grantee): 1 % of residential consideration of $1,000,000 or more. § 1402-b (grantee, city): 0.25 % / 0.5 % /
1.25 % / 2.25 % / 2.5 % / 2.75 % / 2.9 % of residential consideration of 2, 3, 5, 10, 15, 20, 25 million or more. REIT
transfers (§ 1402 (b)) and the lien exclusion are not modelled. -/
def transferCharges (g : CanonGlobal) : List Charge :=
  let ps : List Json := match g.raw.getObjValD "purchases" with | .arr a => a.toList | _ => []
  ps.zipIdx.flatMap fun (p, i) =>
    let reg := strField p "region"
    if strField p "kind" != "realEstate" || !(reg == "NY" || reg == "NYC") then [] else
    let c := pos (intField p "amount")
    let city := reg == "NYC"
    let res := boolField p "residential"
    let units := (c + 499) / 500
    if strField p "nyRole" == "grantor" then
      let add : Bool := city && ((res && c ≥ 3000000) || (!res && c ≥ 2000000))
      let t := if c ≤ 500 then 0 else divR .down (units * (200 + (if add then 125 else 0))) 100
      [charge .transactions "New York real estate transfer tax (grantor)" c id (fun _ => t) (event := s!"purchase {i + 1}") (level := .state)
        (statute := s!"N.Y. Tax Law § 1402 (a) (1){if add then ", (2)" else ""}: per $500 or fractional part of consideration {c}")]
    else
      let mansion : Int := if res && c ≥ 1000000 then divR .down (c * 100) BP else 0
      let supBp : Int := if !(city && res) || c < 2000000 then 0 else if c < 3000000 then 25 else if c < 5000000 then 50
        else if c < 10000000 then 125 else if c < 15000000 then 225 else if c < 20000000 then 250
        else if c < 25000000 then 275 else 290
      let sup : Int := divR .down (c * supBp) BP
      (if mansion == 0 then [] else
        [charge .transactions "New York additional (mansion) tax (grantee)" c id (fun _ => mansion) (event := s!"purchase {i + 1}") (level := .state)
          (statute := "N.Y. Tax Law § 1402-a (a), (b): 1 % of residential consideration of $1,000,000 or more, paid by the grantee")])
      ++ (if sup == 0 then [] else
        [charge .transactions "New York City supplemental transfer tax (grantee)" c id (fun _ => sup) (event := s!"purchase {i + 1}") (level := .state)
          (statute := s!"N.Y. Tax Law § 1402-b (a), (b): {supBp} bp of residential consideration in a city of one million or more, paid by the grantee")])

end UsGlobal.NyPit
