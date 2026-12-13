import UsGlobal.Pit
import UsGlobal.Y2026.Pit.Compare.Us
import UsGlobal.IncomePaymentFacts
import TaxKernel.Keys
import TaxKernel.KeyRead
import UsGlobal.ChargeIds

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
  let f := fun (o : Json) => match o.getObjVal? TaxKernel.K.«adults».name with
    | .ok (.arr a) => setK o "adults" (Json.arr (a.map fun ad =>
        if (ad.getObjVal? TaxKernel.K.«socialSecurity».name).toOption.isSome then setK ad "socialSecurity" (toJson (0 : Nat)) else ad))
    | _ => o
  match j.getObjVal? TaxKernel.K.«household».name with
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
  let filers := (arrJ (h.getObjValD TaxKernel.K.«adults».name)).take (if g.household.married then 2 else 1)
  let per := fun (a : Json) =>
    let pen := pos (TaxKernel.K.«pension».int a)
    let gov := min (pos (TaxKernel.K.«nyGovPension».int a)) pen
    let qual := pen - gov + pos (TaxKernel.K.«iraDistributions».int a)
    gov + (if TaxKernel.K.«age».int a 40 ≥ 61 then min 20000 qual else 0)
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
(2026) worksheets 1-16 (tax.ny.gov/pdf/current_forms/it/it2105i.pdf, sha256 c5476fba…). Statute text (nysenate.gov) refused
(403), so the worksheets are the held reading of (d-1). Rows: (bracket edge, "Recapture Base amount", "Incremental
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
  let c := TaxKernel.K.«county».str h
  let zone0 : Nat :=
    if TaxKernel.K.«city».str h == "NYC" || (["Bronx", "Kings", "New York", "Queens", "Richmond"] : List String).contains c then 1
    else if (["Dutchess", "Nassau", "Orange", "Putnam", "Rockland", "Suffolk", "Westchester"] : List String).contains c then 2
    else 0
  if g.year == 2026 && (TaxKernel.K.«netSelfEmploymentEarnings».has h || TaxKernel.K.«solePropMctdEarnings».has h || TaxKernel.K.«partnerMctdEarnings».has h) then
    let zone : Nat :=
      if TaxKernel.K.«mctdZone».int h == 1 then 1
      else if TaxKernel.K.«mctdZone».int h == 2 then 2
      else zone0
    let soleProp := pos (TaxKernel.K.«solePropMctdEarnings».int h)
    let partner := if TaxKernel.K.«activePartner».bool h then pos (TaxKernel.K.«partnerMctdEarnings».int h) else 0
    let directNe :=
      if TaxKernel.K.«netSelfEmploymentEarnings».has h then
        if TaxKernel.K.«activePartner».has h && !TaxKernel.K.«activePartner».bool h && !TaxKernel.K.«solePropMctdEarnings».has h && !TaxKernel.K.«partnerMctdEarnings».has h then 0
        else pos (TaxKernel.K.«netSelfEmploymentEarnings».int h)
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
def iraSum (g : CanonGlobal) : Int := isum ((arrJ ((hr g).getObjValD TaxKernel.K.«adults».name)).map (fun a => pos (TaxKernel.K.«iraDistributions».int a)))

private def hasKey (j : Json) (k : String) : Bool :=
  (j.getObjVal? k).toOption.isSome && j.getObjValD k != Json.null

private def fdmNycBct (r : Int) : Int :=
  if r ≤ 100000 then 25 else if r ≤ 250000 then 75 else if r ≤ 500000 then 175 else if r ≤ 1000000 then 500
  else if r ≤ 5000000 then 1500 else if r ≤ 25000000 then 3500 else if r ≤ 50000000 then 5000
  else if r ≤ 100000000 then 10000 else if r ≤ 250000000 then 20000 else if r ≤ 500000000 then 50000
  else if r ≤ 1000000000 then 100000 else 200000

/-- NYC Unincorporated Business Tax (N.Y.C. Admin. Code tit. 11 ch. 5, §§ 11-503, 11-510) and
NYC Business / General Corporation Tax (tit. 11 ch. 6 subch. 3-A BCT / subch. 2 GCT).
Official sources: nyc.gov/site/finance/business/business-unincorporated-business-tax-ubt.page,
Form NYC-204 (2025), nyc.gov/.../business-corporation-tax.page, Form NYC-3L (2025).
- UBT: 4% on NYC-allocated taxable income; business tax credit (§ 11-503(b)) is 100% when tax ≤ $3,400,
  0 when tax ≥ $5,400, and tax × (5,400 - tax) / 2,000 when $3,400 < tax < $5,400.
- BCT / GCT: highest of Business Income Base (8.85% standard; 6.5% small business ≤ $1M; 9% financial),
  Capital Base (0.15% less $10,000 reduction, cap $10M for BCT; cap $1M for GCT), and Fixed Dollar Minimum.
Triggered only when `nycBusinessIncome`, `nycUbt`, `nycBct`, or `nycGct` is present (tax years 2025–2026). -/
def nycBusinessCharges (g : CanonGlobal) : List Charge :=
  let y := g.year
  let h := hr g
  if !(y == 2025 || y == 2026) then [] else
  let hasInc := TaxKernel.K.«nycBusinessIncome».has h
  let hasUbt := TaxKernel.K.«nycUbt».has h
  let hasBct := TaxKernel.K.«nycBct».has h
  let hasGct := TaxKernel.K.«nycGct».has h
  if !(hasInc || hasUbt || hasBct || hasGct) then [] else
  let et := (TaxKernel.K.«entityType».str h).toLower
  let isCorp := et == "corporation" || et == "c_corp" || et == "s_corp" || et == "ccorp" || et == "scorp"
  let ubtList : List Charge :=
    if !(hasUbt || (hasInc && !isCorp)) then [] else
    let o := match h.getObjValD TaxKernel.K.«nycUbt».name with | .obj _ => h.getObjValD TaxKernel.K.«nycUbt».name | _ => h
    let ti0 : Int :=
      if TaxKernel.K.«taxableIncome».has o then pos (TaxKernel.K.«taxableIncome».int o)
      else if TaxKernel.K.«nycBusinessIncome».has o then pos (TaxKernel.K.«nycBusinessIncome».int o)
      else if TaxKernel.K.«grossIncome».has o then pos (pos (TaxKernel.K.«grossIncome».int o) - pos (TaxKernel.K.«specificExemption».int o 5000))
      else pos (TaxKernel.K.«nycBusinessIncome».int h)
    let ti := pos (ti0 - pos (TaxKernel.K.«nycUbtSpecificExemption».int h))
    let gross := divR .down (ti * 400) BP
    let cr : Int :=
      if gross ≤ 3400 then gross
      else if gross ≥ 5400 then 0
      else divR .down (gross * (5400 - gross)) 2000
    [charge .cit "New York City unincorporated business tax (UBT)" ti id (fun _ => gross) (credit := cr) (level := .local)
      (statute := "N.Y.C. Admin. Code §§ 11-503 (a), (b), 11-510: 4% on NYC-allocated taxable income; full business tax credit if tax ≤ $3,400, phased out $3,400–$5,400 (Form NYC-204)")]
  let bctList : List Charge :=
    if !(hasBct || hasGct || (hasInc && isCorp)) then [] else
    let isGct := hasGct || et == "s_corp" || et == "scorp"
    let o := match h.getObjValD TaxKernel.K.«nycBct».name with
      | .obj _ => h.getObjValD TaxKernel.K.«nycBct».name
      | _ => match h.getObjValD TaxKernel.K.«nycGct».name with | .obj _ => h.getObjValD TaxKernel.K.«nycGct».name | _ => h
    let bi := pos (TaxKernel.K.«businessIncomeBase».int o (TaxKernel.K.«nycBusinessIncome».int o (TaxKernel.K.«taxableIncome».int o (TaxKernel.K.«nycBusinessIncome».int h))))
    let cap := pos (TaxKernel.K.«capitalBase».int o)
    let rec' := pos (TaxKernel.K.«nycReceipts».int o (TaxKernel.K.«receipts».int o))
    let rateBp : Int :=
      if isGct then 885
      else if TaxKernel.K.«financialCorp».bool o then 900
      else if TaxKernel.K.«smallBusiness».bool o && bi ≤ 1000000 then 650
      else 885
    let incTax := divR .down (bi * rateBp) BP
    let capTax :=
      if isGct then min 1000000 (divR .down (cap * 15) BP)
      else min 10000000 (pos (divR .down (cap * 15) BP - 10000))
    let fdm := fdmNycBct rec'
    let due := max incTax (max capTax fdm)
    [flatCharge .cit (if isGct then "New York City general corporation tax (GCT)" else "New York City business corporation tax (BCT)") due (level := .local)
      (statute := s!"N.Y.C. Admin. Code tit. 11 ch. 6 {if isGct then "subch. 2 (GCT)" else "subch. 3-A (BCT)"}: highest of income base ({rateBp} bp = {incTax}), capital base ({capTax}), and fixed dollar minimum ({fdm})")]
  ubtList ++ bctList

/-- NYC Commercial Rent Tax (N.Y.C. Admin. Code tit. 11 ch. 7, §§ 11-702, 11-704(h)(2), 11-704.3, 11-704.4).
Official sources: nyc.gov/site/finance/business/business-commercial-rent-tax-crt.page, Form CR-A (2025-26).
Manhattan south of the center line of 96th Street; annual base rent ≥ $250,000; 35% statutory base rent
reduction (§ 11-704(h)(2)); 6% tax rate (3.9% effective); sliding-scale credit for $250,000–$300,000
(§ 11-704.3); Small Business Tax Credit when total income < $10M and base rent < $550,000 (§ 11-704.4).
Triggered only when `commercialRent` or `nycCommercialRent` is present (tax years 2025–2026). -/
def nycCrtCharges (g : CanonGlobal) : List Charge :=
  let y := g.year
  let h := hr g
  if !(y == 2025 || y == 2026) then [] else
  if !(TaxKernel.K.«commercialRent».has h || TaxKernel.K.«nycCommercialRent».has h) then [] else
  let o := match h.getObjValD TaxKernel.K.«nycCommercialRent».name with | .obj _ => h.getObjValD TaxKernel.K.«nycCommercialRent».name | _ => h
  let br := pos (TaxKernel.K.«commercialRent».int o (TaxKernel.K.«baseRent».int o (TaxKernel.K.«commercialRent».int h (TaxKernel.K.«nycCommercialRent».int h))))
  let south96 := TaxKernel.K.«manhattanSouth96».bool o (TaxKernel.K.«nycManhattanSouth96».bool h true)
  if !south96 || br < 250000 then
    [charge .goodsOther "New York City commercial rent tax (CRT)" br (fun _ => 0) (fun _ => 0) (level := .local)
      (statute := "N.Y.C. Admin. Code §§ 11-702, 11-704(h)(2): exempt (annual base rent under $250,000 or outside Manhattan south of 96th Street)")]
  else
    let tbr := divR .down (br * 65) 100
    let gross := divR .down (tbr * 6) 100
    let cr1 : Int := if br < 300000 then divR .down (gross * (300000 - br)) 50000 else 0
    let sbtc : Int :=
      if TaxKernel.K.«crtTotalIncome».has o || TaxKernel.K.«totalIncome».has o then
        let totInc := pos (TaxKernel.K.«crtTotalIncome».int o (TaxKernel.K.«totalIncome».int o))
        if totInc < 10000000 && br < 550000 then
          let incFac : Int := if totInc ≤ 5000000 then 100 else divR .halfUp ((10000000 - totInc) * 100) 5000000
          let rentFac : Int := if br < 500000 then 100 else divR .halfUp ((550000 - br) * 100) 50000
          divR .down (pos (gross - cr1) * incFac * rentFac) 10000
        else 0
      else 0
    let cr := min gross (cr1 + sbtc)
    [charge .goodsOther "New York City commercial rent tax (CRT)" br (fun _ => tbr) (fun _ => gross) (credit := cr) (level := .local)
      (statute := "N.Y.C. Admin. Code §§ 11-702, 11-704(h)(2), 11-704.3, 11-704.4: 6% of base rent after 35% reduction (3.9% effective) on Manhattan premises south of 96th St with base rent ≥ $250,000; sliding-scale and small business credits (Form CR-A)")]

/-- New York Mortgage Recording Tax (N.Y. Tax Law art. 11, §§ 253(1), 253(1-a), 253(2), 253-a et seq.).
Official sources: tax.ny.gov/pit/mortgage/mtgidx.htm (updated Dec 30, 2025), Form MT-15 (1/25) Tables 1–5.
Per $100 (or major fraction > $50) of principal: basic $0.50, special additional $0.25, additional $0.30
in MCTD / $0.25 other counties / $0 opt-out counties (less $10,000 principal exemption for 1- or 2-family
residence), plus local tax (NYC $1.00 < $500k, $1.125 ≥ $500k 1-3 family, $1.75 ≥ $500k other; county/city
local rates per Tables 4–5). Triggered only when `nyMortgage` or `nyMortgageAmount` is present (2025–2026). -/
def nyMrtCharges (g : CanonGlobal) : List Charge :=
  let y := g.year
  let h := hr g
  if !(y == 2025 || y == 2026) then [] else
  if !(TaxKernel.K.«nyMortgage».has h || TaxKernel.K.«nyMortgageAmount».has h) then [] else
  let o := match h.getObjValD TaxKernel.K.«nyMortgage».name with | .obj _ => h.getObjValD TaxKernel.K.«nyMortgage».name | _ => h
  let amt := pos (TaxKernel.K.«amount».int o (TaxKernel.K.«nyMortgageAmount».int h))
  if amt == 0 then [] else
  let units := (amt + 49) / 100
  let res12 := TaxKernel.K.«residential1to2».bool o
  let res13 := TaxKernel.K.«residential1to3».bool o res12
  let addAmt := pos (amt - (if res12 then 10000 else 0))
  let addUnits := (addAmt + 49) / 100
  let county := (TaxKernel.K.«county».str o (TaxKernel.K.«county».str h)).toLower
  let city := (TaxKernel.K.«city».str o (TaxKernel.K.«city».str h)).toLower
  let isNyc : Bool := city == "nyc" || city == "new york" ||
    (["new york", "manhattan", "bronx", "kings", "brooklyn", "queens", "richmond", "staten island"] : List String).contains county
  let isMctd : Bool := isNyc ||
    (["dutchess", "nassau", "orange", "putnam", "rockland", "suffolk", "westchester"] : List String).contains county
  let isAddOptOut : Bool :=
    (["chemung", "jefferson", "montgomery", "st. lawrence", "st lawrence", "tioga", "ulster",
      "broome", "chenango", "columbia", "greene", "hamilton", "herkimer", "lewis", "madison",
      "otsego", "schoharie", "sullivan", "yates"] : List String).contains county
  let addRate : Int := if isMctd then 300 else if isAddOptOut then 0 else 250
  let local25Counties : List String :=
    ["albany", "broome", "cattaraugus", "chautauqua", "chenango", "cortland", "essex", "genesee",
     "hamilton", "herkimer", "lewis", "livingston", "madison", "otsego", "rensselaer", "rockland",
     "schenectady", "schoharie", "steuben", "sullivan", "warren", "washington", "wayne",
     "westchester", "wyoming", "yates"]
  let localRate : Int :=
    if isNyc then (if amt < 500000 then 1000 else if res13 then 1125 else 1750)
    else if city == "yonkers" then 750
    else if county == "columbia" || county == "greene" then 500
    else if local25Counties.contains county then 250
    else 0
  let stateTax := divR .halfUp (units * 750 + addUnits * addRate) 1000
  let localTax := divR .halfUp (units * localRate) 1000
  [charge .transactions "New York mortgage recording tax (state)" amt id (fun _ => stateTax) (level := .state)
    (statute := s!"N.Y. Tax Law art. 11 §§ 253(1) ($0.50/$100 basic), 253(1-a) ($0.25/$100 special additional), 253(2) (${addRate}/1000 per $100 additional{if res12 then ", less $10,000 1-2 family exemption" else ""})")]
  ++ (if localTax == 0 then [] else
    [charge .transactions "New York mortgage recording tax (local)" amt id (fun _ => localTax) (level := .local)
      (statute := s!"N.Y. Tax Law art. 11 § 253-a et seq. / Form MT-15 Tables 4–5: local mortgage recording tax ({localRate}/1000 per $100)")])

/-- New York Stock Transfer Tax (N.Y. Tax Law art. 12, §§ 270, 280-a).
Official source: tax.ny.gov/bus/stock/stktridx.htm (updated Dec 31, 2024).
Per-share rates (§ 270): non-sale $0.025; sale < $5: $0.0125; $5–<$10: $0.025; $10–<$20: $0.0375; ≥ $20: $0.05.
Statutory 100% rebate (§ 280-a) reduces net tax due to $0.
Triggered only when `nyStockTransfer` is present (tax years 2025–2026). -/
def nySttCharges (g : CanonGlobal) : List Charge :=
  let y := g.year
  let h := hr g
  if !(y == 2025 || y == 2026) || !TaxKernel.K.«nyStockTransfer».has h then [] else
  let o := h.getObjValD TaxKernel.K.«nyStockTransfer».name
  let shares := pos (TaxKernel.K.«shares».int o)
  let priceCents : Int :=
    if TaxKernel.K.«pricePerShareCents».has o then pos (TaxKernel.K.«pricePerShareCents».int o)
    else pos (TaxKernel.K.«pricePerShare».int o) * 100
  let isSale := TaxKernel.K.«isSale».bool o true
  let rate10000 : Int :=
    if !isSale then 250
    else if priceCents < 500 then 125
    else if priceCents < 1000 then 250
    else if priceCents < 2000 then 375
    else 500
  let gross := divR .halfUp (shares * rate10000) 10000
  [charge .transactions "New York stock transfer tax" shares id (fun _ => gross) (credit := gross) (level := .state)
    (statute := s!"N.Y. Tax Law art. 12 §§ 270 ({rate10000}/10000 per share = ${gross} gross), 280-a (100% statutory rebate; $0 net tax due)")]

/-- Schedule 1 Table 1 (laden non-Thruway miles, tractors and trucks) HUT rates in ten-thousandths of $1/mile
(N.Y. Tax Law §§ 503, 503-b; Form MT-903-I). Automotive fuel carriers (Schedule 2 Table 6) are 10/14 of Table 1. -/
private def nyHutTable1Rate (w : Int) : Int :=
  if w ≤ 18000 then 0 else if w ≤ 20000 then 84 else if w ≤ 22000 then 98
  else if w ≤ 24000 then 112 else if w ≤ 26000 then 126 else if w ≤ 28000 then 133
  else if w ≤ 30000 then 140 else if w ≤ 32000 then 147 else if w ≤ 34000 then 154
  else if w ≤ 36000 then 161 else if w ≤ 38000 then 168 else if w ≤ 40000 then 175
  else if w ≤ 42000 then 182 else if w ≤ 44000 then 196 else if w ≤ 46000 then 210
  else if w ≤ 48000 then 224 else if w ≤ 50000 then 238 else if w ≤ 52000 then 252
  else if w ≤ 54000 then 266 else if w ≤ 56000 then 280 else if w ≤ 58000 then 294
  else if w ≤ 60000 then 308 else if w ≤ 62000 then 322 else if w ≤ 64000 then 336
  else if w ≤ 66000 then 357 else if w ≤ 68000 then 378 else if w ≤ 70000 then 399
  else if w ≤ 72000 then 420 else if w ≤ 74000 then 455 else if w ≤ 76000 then 490
  else if w ≤ 78000 then 518 else if w ≤ 80000 then 546
  else 546 + 28 * ((w - 80000 + 1999) / 2000)

/-- New York Highway Use Tax (HUT, N.Y. Tax Law art. 21 §§ 503, 503-b; Form MT-903-I) and
Fuel Use Tax / IFTA (N.Y. Tax Law art. 21-A § 523; Form IFTA-105 Q1 2026 NY rates: diesel $0.3805/gal,
gasoline/ethanol $0.398/gal, propane/LPG $0.24/gal).
Triggered only when `nyHut` (2025–2026) or `nyIfta` (2026) is present. -/
def nyHutIftaCharges (g : CanonGlobal) : List Charge :=
  let y := g.year
  let h := hr g
  let hutList : List Charge :=
    if !(y == 2025 || y == 2026) || !TaxKernel.K.«nyHut».has h then [] else
    let o := h.getObjValD TaxKernel.K.«nyHut».name
    let w := pos (TaxKernel.K.«grossWeight».int o)
    let miles := pos (TaxKernel.K.«miles».int o)
    let r0 := nyHutTable1Rate w
    let rate := if TaxKernel.K.«fuelCarrier».bool o then (r0 * 10) / 14 else r0
    let due := divR .halfUp (miles * rate) 10000
    [charge .goodsOther "New York highway use tax (HUT)" miles id (fun _ => due) (level := .state)
      (statute := s!"N.Y. Tax Law art. 21 §§ 503, 503-b (Form MT-903-I Table {if TaxKernel.K.«fuelCarrier».bool o then "6" else "1"}): {w} lbs gross weight, rate {rate}/10000 per mile on {miles} non-Thruway miles")]
  let iftaList : List Charge :=
    if y != 2026 || !TaxKernel.K.«nyIfta».has h then [] else
    let o := h.getObjValD TaxKernel.K.«nyIfta».name
    let gal := pos (TaxKernel.K.«gallons».int o)
    let ft := (TaxKernel.K.«fuelType».str o "diesel").toLower
    let rate10000 : Int :=
      if ft == "gasoline" || ft == "gasohol" || ft == "ethanol" then 3980
      else if ft == "propane" || ft == "lpg" then 2400
      else 3805
    let due := divR .halfUp (gal * rate10000) 10000
    [charge .goodsOther "New York fuel use tax (IFTA)" gal id (fun _ => due) (level := .state)
      (statute := s!"N.Y. Tax Law art. 21-A § 523 (Form IFTA-105 Q1 2026): {ft} rate {rate10000}/10000 per gallon on {gal} gallons")]
  hutList ++ iftaList

/-- New York TNC Assessment (N.Y. Tax Law art. 29-B § 1292) and Manhattan Congestion Surcharge
(N.Y. Tax Law art. 29-C § 1299-a).
Official sources: tax.ny.gov/bus/tnc/assessment.htm, tax.ny.gov/bus/cs/csidx.htm (updated Dec 30, 2025).
- TNC assessment: 4% of gross trip fare on TNC prearranged trips originating in NY outside NYC and
  terminating anywhere in NY.
- Congestion surcharge (Manhattan south of and excluding 96th Street): $2.75 per non-medallion FHV trip,
  $2.50 per medallion taxicab trip, $0.75 per pool trip.
Triggered only when `nyTnc`, `nyTncGrossFares`, or `nyCongestionSurcharge` is present (2025–2026). -/
def nyTncCongestionCharges (g : CanonGlobal) : List Charge :=
  let y := g.year
  let h := hr g
  if !(y == 2025 || y == 2026) then [] else
  let tncList : List Charge :=
    if !(TaxKernel.K.«nyTnc».has h || TaxKernel.K.«nyTncGrossFares».has h) then [] else
    let o := match h.getObjValD TaxKernel.K.«nyTnc».name with | .obj _ => h.getObjValD TaxKernel.K.«nyTnc».name | _ => h
    let fares := pos (TaxKernel.K.«grossTripFares».int o (TaxKernel.K.«nyTncGrossFares».int h))
    let qual := TaxKernel.K.«originOutsideNyc».bool o true && TaxKernel.K.«destinationInNy».bool o true
    let due := if qual then divR .down (fares * 400) BP else 0
    [charge .goodsOther "New York TNC assessment (art. 29-B)" fares id (fun _ => due) (level := .state)
      (statute := "N.Y. Tax Law art. 29-B § 1292: 4% assessment on gross trip fare of prearranged TNC trips originating in NY outside NYC and terminating in NY")]
  let csList : List Charge :=
    if !TaxKernel.K.«nyCongestionSurcharge».has h then [] else
    let o := h.getObjValD TaxKernel.K.«nyCongestionSurcharge».name
    let fhv := pos (TaxKernel.K.«fhvTrips».int o)
    let taxi := pos (TaxKernel.K.«taxiTrips».int o)
    let pool := pos (TaxKernel.K.«poolTrips».int o)
    let due := divR .halfUp (fhv * 275 + taxi * 250 + pool * 75) 100
    [charge .goodsOther "New York congestion surcharge (art. 29-C)" (fhv + taxi + pool) id (fun _ => due) (level := .state)
      (statute := "N.Y. Tax Law art. 29-C § 1299-a: Manhattan south of 96th St congestion surcharge ($2.75 FHV, $2.50 medallion taxi, $0.75 pool trip)")]
  tncList ++ csList

/-- N.Y. Tax Law § 952(b) / Form ET-706 (2026) Tax Table (tax.ny.gov/pdf/current_forms/et/et706.pdf,
fetched 2026-12-04): 15 brackets from 3.06% up to $500,000 through $1,082,800 + 16% over $10,100,000. -/
private def nyEstateTaxTable (e : Int) : Int :=
  if e ≤ 0 then 0
  else if e ≤ 500000 then divR .halfUp (e * 306) 10000
  else if e ≤ 1000000 then 15300 + divR .halfUp ((e - 500000) * 500) 10000
  else if e ≤ 1500000 then 40300 + divR .halfUp ((e - 1000000) * 550) 10000
  else if e ≤ 2100000 then 67800 + divR .halfUp ((e - 1500000) * 650) 10000
  else if e ≤ 2600000 then 106800 + divR .halfUp ((e - 2100000) * 800) 10000
  else if e ≤ 3100000 then 146800 + divR .halfUp ((e - 2600000) * 880) 10000
  else if e ≤ 3600000 then 190800 + divR .halfUp ((e - 3100000) * 960) 10000
  else if e ≤ 4100000 then 238800 + divR .halfUp ((e - 3600000) * 1040) 10000
  else if e ≤ 5100000 then 290800 + divR .halfUp ((e - 4100000) * 1120) 10000
  else if e ≤ 6100000 then 402800 + divR .halfUp ((e - 5100000) * 1200) 10000
  else if e ≤ 7100000 then 522800 + divR .halfUp ((e - 6100000) * 1280) 10000
  else if e ≤ 8100000 then 650800 + divR .halfUp ((e - 7100000) * 1360) 10000
  else if e ≤ 9100000 then 786800 + divR .halfUp ((e - 8100000) * 1440) 10000
  else if e ≤ 10100000 then 930800 + divR .halfUp ((e - 9100000) * 1520) 10000
  else 1082800 + divR .halfUp ((e - 10100000) * 1600) 10000

/-- N.Y. Tax Law § 952(c) / Form ET-706-I (2026) Applicable Credit Worksheet (tax.ny.gov/pit/estate/etidx.htm,
tax.ny.gov/pdf/current_forms/et/et706i.pdf, fetched 2026-12-04): "for dates of death on or after January 1, 2026,
through December 31, 2026 is $7,350,000"; 5% cliff ($367,500) to $7,717,500; zero credit above $7,717,500. -/
def nyEstateTax2026 (taxable : Int) : Int :=
  if taxable ≤ 7350000 then 0
  else if taxable ≤ 7717500 then
    let ratio := divR .down ((taxable - 7350000) * 10000) 367500
    let creditBase := divR .halfUp (7350000 * (10000 - ratio)) 10000
    pos (nyEstateTaxTable taxable - nyEstateTaxTable creditBase)
  else nyEstateTaxTable taxable

/-- N.Y. Tax Law §§ 955(c), 960 (Form ET-706 / ET-706-I 2026, fetched 2026-12-04):
- § 960 nonresident estate tax: excludes intangible property and out-of-state real/tangible property,
  and excludes works of art loaned to a public gallery in New York solely for exhibition (`nyLoanedGalleryArt`).
- § 955(c) New York-only QTIP election on Form ET-706 when no federal estate tax return is required
  (`!federalEstateReturnRequired`): reduces NY taxable estate by `nyQtipElection`.
Guarded strictly to tax year 2026; triggers only when estate keys are present on household. -/
def nyEstateCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "NY" then [] else
  let estateKeys : List String := ["nyTaxableEstate", "nyRealProperty", "nyTangibleProperty", "nyQtipElection", "nyIncludibleQtip"]
  if !(estateKeys.any (hasKey h ·)) then [] else
  let resident : Bool := TaxKernel.K.«nyResident».bool h (TaxKernel.K.«resident».bool h true) && !TaxKernel.K.«nonresident».bool h
  let qtipDed : Int := if TaxKernel.K.«federalEstateReturnRequired».bool h then 0 else pos (TaxKernel.K.«nyQtipElection».int h)
  let gifts3 : Int := pos (TaxKernel.K.«nyGiftsWithin3Years».int h)
  let inclQtip : Int := pos (TaxKernel.K.«nyIncludibleQtip».int h)
  let loanedArt : Int := pos (TaxKernel.K.«nyLoanedGalleryArt».int h)
  let estateDed : Int := pos (TaxKernel.K.«nyEstateDeductions».int h)
  let nyTaxable : Int :=
    if !resident then
      if TaxKernel.K.«nyRealProperty».has h || TaxKernel.K.«nyTangibleProperty».has h then
        pos (pos (TaxKernel.K.«nyRealProperty».int h) + pos (TaxKernel.K.«nyTangibleProperty».int h) + gifts3 + inclQtip - estateDed - loanedArt - qtipDed)
      else
        pos (pos (TaxKernel.K.«nyTaxableEstate».int h) + gifts3 + inclQtip - estateDed - loanedArt - qtipDed)
    else
      pos (pos (TaxKernel.K.«nyTaxableEstate».int h) + gifts3 + inclQtip - estateDed - qtipDed)
  let due := nyEstateTax2026 nyTaxable
  [charge .estate "New York estate tax" nyTaxable id (fun _ => due) (level := .state)
    (statute := s!"N.Y. Tax Law §§ 952(b)-(c), 955(c), 960 (2026 BEA $7,350,000; resident={resident}, QTIP ded={qtipDed}, loaned gallery art excl={loanedArt}; Form ET-706/ET-706-I 2026)")]

/-- N.Y. Tax Law art. 9 (§§ 186-a, 186-c, 186-e) and art. 33 (§§ 1501, 1502-a, 1505, 1505-a)
(Forms CT-33-NL-I, CT-33, CT-186-E, tax.ny.gov, fetched 2026-12-04):
- Art. 33 non-life insurer (CT-33-NL): 1.75% accident & health premiums, 2.0% other premiums, $250 minimum; 17% MTA surcharge (§ 1505-a).
- Art. 33 life insurer (CT-33): max(7.1% ENI, 0.16% capital, 9.0% alt base, $250) + 0.08% subsidiary capital + 0.7% premiums,
  subject to 1.5% premium floor (§ 1505(b)) and 2.0% premium cap (§ 1505(a)(2)); 17% MTA surcharge (§ 1505-a).
- Art. 9 § 186-e telecom: 2.5% general telecom receipts (+ 0.595% MCTD surcharge § 186-c); 2.9% mobile telecom (+ 0.721% MCTD surcharge).
- Art. 9 § 186-a utility gross income: 2.5% of gross income if > $500 (+ 0.595% MCTD surcharge § 186-c(1)(a)).
Guarded strictly to tax year 2026. -/
def nyArt9And33ChargesFrom (y : Nat) (o : Json) : List Charge :=
  if y != 2026 || TaxKernel.K.«usState».str o != "NY" then [] else
  let et := TaxKernel.K.«entityType».str o
  let county := TaxKernel.K.«county».str o
  let inMctd : Bool := TaxKernel.K.«inMctd».bool o || (["Bronx", "Kings", "New York", "Queens", "Richmond", "Dutchess", "Nassau", "Orange", "Putnam", "Rockland", "Suffolk", "Westchester"] : List String).contains county
  let mctdBp : Int := min 10000 (pos (TaxKernel.K.«mctdShareBp».int o (if inMctd then 10000 else 0)))
  -- Article 33 insurance corporation franchise tax
  let isLife : Bool := et == "lifeInsurer" || TaxKernel.K.«lifeInsurer».bool o
  let isInsurer : Bool := isLife || et == "insurer" || et == "nonLifeInsurer"
    || TaxKernel.K.«nyPremiums».has o || TaxKernel.K.«nyAccidentHealthPremiums».has o || TaxKernel.K.«nyOtherPremiums».has o
  let insCharges : List Charge :=
    if !isInsurer then []
    else if isLife then
      let prem := pos (TaxKernel.K.«nyPremiums».int o) + pos (TaxKernel.K.«nyAccidentHealthPremiums».int o) + pos (TaxKernel.K.«nyOtherPremiums».int o)
      let eni := pos (TaxKernel.K.«nyEni».int o)
      let cap := pos (TaxKernel.K.«nyCapital».int o)
      let alt := pos (TaxKernel.K.«nyAltBase».int o)
      let subCap := pos (TaxKernel.K.«nySubsidiaryCapital».int o)
      let b1 := divR .halfUp (eni * 71) 1000
      let b2 := divR .halfUp (cap * 16) 10000
      let b3 := divR .halfUp (alt * 90) 1000
      let base := max (max b1 b2) (max b3 250) + divR .halfUp (subCap * 8) 10000 + divR .halfUp (prem * 7) 1000
      let flr := divR .halfUp (prem * 15) 1000
      let capLim := divR .halfUp (prem * 20) 1000
      let tax := if prem > 0 then min (max base flr) capLim else max base 250
      let mta := if mctdBp == 0 then 0 else divR .halfUp (tax * mctdBp * 17) 1000000
      [charge .cit "New York Article 33 life insurance franchise tax" prem id (fun _ => tax) (level := .state)
        (statute := "N.Y. Tax Law art. 33 §§ 1501, 1502, 1505(a)(2), 1505(b) (Form CT-33, 2026): base tax + 0.7% premiums subject to 1.5% floor and 2.0% cap")]
      ++ (if mta == 0 then [] else
        [flatCharge .cit "New York Article 33 MTA surcharge (§ 1505-a)" mta (level := .state)
          (statute := s!"N.Y. Tax Law § 1505-a (2026): 17% MTA surcharge on Article 33 tax attributable to MCTD ({mctdBp} bp)")])
    else
      let ah := pos (TaxKernel.K.«nyAccidentHealthPremiums».int o)
      let oth := pos (TaxKernel.K.«nyOtherPremiums».int o)
      let totP := if TaxKernel.K.«nyAccidentHealthPremiums».has o || TaxKernel.K.«nyOtherPremiums».has o then ah + oth else pos (TaxKernel.K.«nyPremiums».int o)
      let rawTax :=
        if TaxKernel.K.«nyAccidentHealthPremiums».has o || TaxKernel.K.«nyOtherPremiums».has o then
          divR .halfUp (ah * 175) 10000 + divR .halfUp (oth * 200) 10000
        else
          divR .halfUp (pos (TaxKernel.K.«nyPremiums».int o) * 200) 10000
      let tax := max 250 rawTax
      let mta := if mctdBp == 0 then 0 else divR .halfUp (tax * mctdBp * 17) 1000000
      [charge .cit "New York Article 33 insurance franchise tax" totP id (fun _ => tax) (level := .state)
        (statute := "N.Y. Tax Law art. 33 § 1502-a (Form CT-33-NL, 2026): 1.75% accident & health premiums, 2.0% other premiums, $250 minimum")]
      ++ (if mta == 0 then [] else
        [flatCharge .cit "New York Article 33 MTA surcharge (§ 1505-a)" mta (level := .state)
          (statute := s!"N.Y. Tax Law § 1505-a (2026): 17% MTA surcharge on Article 33 tax attributable to MCTD ({mctdBp} bp)")])
  -- Article 9 § 186-e telecom excise and § 186-a utility gross income tax
  let tel := pos (TaxKernel.K.«nyTelecomReceipts».int o)
  let mob := pos (TaxKernel.K.«nyMobileTelecomReceipts».int o)
  let util := pos (TaxKernel.K.«nyUtilityGrossIncome».int o)
  let telTax := divR .halfUp (tel * 25) 1000
  let mobTax := divR .halfUp (mob * 29) 1000
  let utilTax := if util > 500 then divR .halfUp (util * 25) 1000 else 0
  let mctdTel := if TaxKernel.K.«mctdTelecomReceipts».has o then pos (TaxKernel.K.«mctdTelecomReceipts».int o) else divR .halfUp (tel * mctdBp) 10000
  let mctdMob := if TaxKernel.K.«mctdMobileTelecomReceipts».has o then pos (TaxKernel.K.«mctdMobileTelecomReceipts».int o) else divR .halfUp (mob * mctdBp) 10000
  let mctdUtil := if TaxKernel.K.«mctdUtilityGrossIncome».has o then pos (TaxKernel.K.«mctdUtilityGrossIncome».int o) else divR .halfUp (util * mctdBp) 10000
  let telMta := divR .halfUp (mctdTel * 595) 100000
  let mobMta := divR .halfUp (mctdMob * 721) 100000
  let utilMta := if util > 500 then divR .halfUp (mctdUtil * 595) 100000 else 0
  let art9Charges : List Charge :=
    (if tel + mob == 0 then [] else
      [charge .goodsOther "New York Article 9 telecommunications excise (§ 186-e)" (tel + mob) id (fun _ => telTax + mobTax) (level := .state)
        (statute := "N.Y. Tax Law § 186-e (Form CT-186-E, 2026): 2.5% general telecommunication services, 2.9% mobile telecommunications")])
    ++ (if util == 0 then [] else
      [charge .goodsOther "New York Article 9 utility gross income tax (§ 186-a)" util id (fun _ => utilTax) (level := .state)
        (statute := "N.Y. Tax Law § 186-a (Form CT-186-E, 2026): 2.5% of gross income exceeding $500")])
    ++ (if telMta + mobMta + utilMta == 0 then [] else
      [flatCharge .goodsOther "New York Article 9 MTA surcharge (§ 186-c)" (telMta + mobMta + utilMta) (level := .state)
        (statute := "N.Y. Tax Law § 186-c (Form CT-186-E, 2026): 0.595% MCTD general telecom/utility surcharge, 0.721% MCTD mobile telecom surcharge")])
  insCharges ++ art9Charges

def nyAdditionalCharges (g : CanonGlobal) : List Charge :=
  nycBusinessCharges g ++ nycCrtCharges g ++ nyMrtCharges g ++ nySttCharges g ++ nyHutIftaCharges g ++ nyTncCongestionCharges g
    ++ nyEstateCharges g ++ nyArt9And33ChargesFrom g.year (hr g)

def charges (g : CanonGlobal) (agi0 : Int) : List Charge :=
  let h := hr g
  -- § 612 (a): federal AGI includes the IRA distributions (§ 612 (c) (3-a) subtraction in `nySubtractions`)
  let agi := agi0 + iraSum g
  let hh := g.household
  let y := g.year
  let mfs : Bool := TaxKernel.K.«filingStatus».str h == "MFS" || (hh.married && hh.adults.length < 2)
  let status : String := if mfs then "MFS" else if hh.married then "MFJ" else if !hh.children.isEmpty then "HOH" else "S"
  -- § 614 (a)-(e) amounts adjusted under (f) (§ 601-a cost of living 2013-2017): 8,000 / 16,050 / 11,200 / 8,000; dependent 3,100
  let std : Int :=
    if TaxKernel.K.«claimedAsDependent».bool h then 3100
    else if status == "MFJ" then 16050 else if status == "HOH" then 11200 else 8000
  -- § 616 (a): $1,000 for each dependent (IRC § 151 (c))
  let exemp : Int := 1000 * hh.children.length
  -- § 601 (e): resident / nonresident status (determined before § 612(b)(43) addback)
  let a0 := (match h.getObjValD TaxKernel.K.«adults».name with | Json.arr xs => xs.toList | _ => []).head?.getD Json.null
  let resident : Bool := TaxKernel.K.«nyResident».bool h (TaxKernel.K.«resident».bool h true) && !TaxKernel.K.«nonresident».bool h
    && (a0.getObjValD TaxKernel.K.«resident».name) != Json.bool false && (a0.getObjValD TaxKernel.K.«taxResident».name) != Json.bool false
  -- USC-US-ST-b007e415: N.Y. Tax Law §§ 606(kkk), 863, 612(b)(43) (IT-653 & IT-225 code A-219):
  --   direct owner's refundable NY PTET credit and mandatory federal AGI addback.
  -- USC-US-ST-a755103d: N.Y. Tax Law §§ 620(b), 612(b)(43) (IT-112-R & IT-225 code A-220):
  --   resident credit for substantially similar other-state PTET and mandatory federal AGI addback.
  let getI (k : String) (d : Int := 0) : Int := intField h k (intField g.raw k d)
  let getB (k : String) (d : Bool := false) : Bool := boolField h k (boolField g.raw k d)
  let nyPtetCr : Int := if y ≥ 2025 then pos (getI "nyPtetCredit") else 0
  let ostPtet : Int := if y ≥ 2025 then pos (getI "otherStatePtetPaid") else 0
  let hasPtet : Bool := nyPtetCr > 0 || ostPtet > 0
  let agiBase : Int := if agi > 0 || !hasPtet then agi else pos (getI "nyAgi" (getI "fedAgi" (getI "otherStateSourceIncome")))
  let ptetAdd : Int :=
    if !hasPtet || getB "ptetAlreadyAddedBack" then 0
    else nyPtetCr + (if resident then ostPtet else 0)
  -- § 612 (b)(43) & (c): PTET addback and subtractions from federal AGI (see `nySubtractions`)
  let nyAgi : Int := pos (agiBase + ptetAdd - nySubtractions g agiBase)
  let ti := pos (nyAgi - std - exemp)
  -- § 601 (d-1): supplemental tax (worksheets) on New York AGI over $107,650
  let regular := nyRecaptureTax y status nyAgi ti
  let tax := regular
  let wagesSe : Int := hh.adults.foldl (fun s p => s + p.wages + p.selfEmployment) 0
  let src : Int := TaxKernel.K.«nySourceIncome».int h (TaxKernel.K.«nySourceWages».int h wagesSe)
  let allocDenom : Int := if hasPtet then nyAgi else agi
  let due : Int := if resident || allocDenom ≤ 0 then tax else divR .down (tax * max 0 (min src allocDenom)) allocDenom
  -- § 620 & § 620(b): resident credit for income tax (and substantially similar PTET) of another state
  let ost : Int :=
    if ostPtet == 0 then
      let ostInc : Int := min (pos (TaxKernel.K.«otherStateIncome».int h agi)) (pos agi)
      if !resident || agi ≤ 0 then 0 else min (pos (TaxKernel.K.«otherStateTaxPaid».int h)) (divR .down (due * ostInc) agi)
    else
      let ostSrc : Int := getI "otherStateSourceIncome" (getI "otherStateIncome" nyAgi)
      let ostInc : Int := min (pos ostSrc) (pos nyAgi)
      if !resident || nyAgi ≤ 0 then 0
      else min (pos (getI "otherStateTaxPaid") + ostPtet) (divR .down (due * ostInc) nyAgi)
  let dep := TaxKernel.K.«claimedAsDependent».bool h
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
    else divR .down (fedCare2025 agi (TaxKernel.K.«childCareExpenses».int h) nQual lowEarn * nyCarePctBp agi) 10000
  -- § 606 (d) (1): earned income credit, 30 % of the federal credit (IT-215 line 11 "rate 30% (.30)"), reduced by the
  -- household credit allowed (IT-215 lines 13-16: min(household credit, tax less § 620 credit)); refundable (§ 606 (d) (2))
  let fedE : Int := if !resident then 0 else pos ((fedEitc? g g.raw).getD 0)
  let nyEic : Int := if fedE = 0 then 0 else pos (divR .down (fedE * 30) 100 - min hhCr (pos (due - ost)))
  -- § 606 (e): real property tax credit (IT-214 2025; the figures are fixed in the statute): full-year resident, not a
  -- dependent, FAGI ≤ 18,000, property value ≤ 85,000, not public housing, average monthly adjusted rent ≤ 450;
  -- line 18 = 25 % of adjusted rent + real property taxes; no credit if FAGI × Table 1 rate ≥ line 18; Table A (65+) / B
  let fagi : Int := pos agi
  let rent : Int := pos (TaxKernel.K.«nyAdjustedRent».int h (TaxKernel.K.«rentPaid».int h))
  let rentMonths : Int := max 1 (TaxKernel.K.«rentMonths».int h 12)
  let rptLine18 : Int := divR .down (rent * 25) 100 + pos (TaxKernel.K.«propertyTaxPaid».int h)
  let rptRate : Int := if fagi ≤ 3000 then 35 else if fagi ≤ 5000 then 40 else if fagi ≤ 7000 then 45
    else if fagi ≤ 9000 then 50 else if fagi ≤ 11000 then 55 else if fagi ≤ 14000 then 60 else 65
  let senior : Bool := filers.any (fun a => a.age ≥ 65) || hh.children.any (fun c => c.age ≥ 65)
  let rptAmt : Int := if senior then
      (if fagi ≤ 3000 then 375 else if fagi ≤ 5000 then 330 else if fagi ≤ 7000 then 300 else if fagi ≤ 9000 then 260
       else if fagi ≤ 11000 then 230 else if fagi ≤ 14000 then 200 else 150)
    else (if fagi ≤ 5000 then 75 else if fagi ≤ 9000 then 70 else if fagi ≤ 14000 then 60 else 50)
  let rptOk : Bool := resident && !dep && fagi ≤ 18000 && rptLine18 > 0
    && TaxKernel.K.«propertyValue».int h 0 ≤ 85000 && !TaxKernel.K.«publicHousing».bool h
    && divR .down rent rentMonths ≤ 450 && divR .down (fagi * rptRate) 1000 < rptLine18
  let rpt : Int := if rptOk then rptAmt else 0
  -- § 606 (t): college tuition credit (IT-272 2025), full-year residents, not a dependent; tuition per student capped at
  -- 10,000 (one student unless `nyTuitionByStudent` lists the amounts); under 5,000: lesser of the total and 200; else 4 %
  let tuitList : List Int := match h.getObjValD TaxKernel.K.«nyTuitionByStudent».name with
    | Json.arr xs => xs.toList.map (fun j => match j.getInt? with | .ok n => n | _ => 0)
    | _ => [pos (TaxKernel.K.«tuitionPaid».int h)]
  let tuit : Int := isum (tuitList.map (fun t => min (pos t) 10000))
  let tuitCr : Int := if !resident || dep || tuit ≤ 0 then 0 else if tuit < 5000 then min tuit 200 else divR .down (tuit * 4) 100
  -- § 606 (d) (6): noncustodial parent EIC (IT-209 2025, Schedule A), in place of the § 606 (d) (1) credit when greater.
  -- Input flag `nyNoncustodialParent` stands for IT-209 lines 3-5 (parent of a child under 18 not living with the taxpayer,
  -- support order through a NYS support collection unit for half the year, support paid in full). Modelled: full-year
  -- resident, age 18 or older, investment income limit (IRC § 32 (i)); greater of 20 % of the federal EIC with one
  -- qualifying child (single phase-out, lines 18-24) and 2.5 × the federal EIC with no qualifying child (joint column for
  -- MFJ, lines 25-31), from the federal EIC tables of the year; not reduced by the household credit; refundable.
  let ncEarn : Int := isum earns
  let ncInv : Int := pos (TaxKernel.K.«interest».int h) + pos (TaxKernel.K.«dividends».int h) + pos (TaxKernel.K.«capitalGains».int h)
  let ncLimit : Int := if y ≥ 2026 then TaxCode26.Individual.D.eicInvestmentLimit else TaxCode.Individual.D.eicInvestmentLimit
  let ncEic : Int :=
    if !resident || !TaxKernel.K.«nyNoncustodialParent».bool h || ncEarn ≤ 0 || ncInv > ncLimit
      || !(filers.all (fun a => a.age ≥ 18)) || (y != 2025 && y != 2026) then 0
    else
      let w : Nat → Bool → Int := fun k j => if y ≥ 2026 then TaxCode26.Individual.D.eicWorksheet k j ncEarn (pos agi)
        else TaxCode.Individual.D.eicWorksheet k j ncEarn (pos agi)
      max (divR .down (w 1 false * 20) 100) (divR .down (w 0 (status == "MFJ") * 25) 10)
  let eicUsed : Int := max nyEic ncEic
  -- N.Y. Tax Law § 606(eee) (tax.ny.gov/star/types.htm, eligibility.htm, fetched 2026-12-04):
  -- STAR property tax credit (2026): primary residence homeowners with income ≤ $500,000 (Basic STAR, first $30,000 full value)
  -- or age 65+ with income ≤ $110,750 (Enhanced STAR, 2026-2027 school year). Guarded strictly to y == 2026.
  let starEligBasic : Bool := y == 2026 && resident && TaxKernel.K.«homeowner».bool h && TaxKernel.K.«primaryResidence».bool h && agi ≤ 500000
  let starEligEnh : Bool := starEligBasic && senior && agi ≤ 110750 && (TaxKernel.K.«nyEnhancedStarExemption».has h || TaxKernel.K.«enhancedStar».bool h)
  let starBase : Int :=
    if starEligEnh && TaxKernel.K.«nyEnhancedStarExemption».has h then
      min (pos (TaxKernel.K.«homeValue».int h (pos (TaxKernel.K.«nyEnhancedStarExemption».int h)))) (pos (TaxKernel.K.«nyEnhancedStarExemption».int h))
    else
      min (pos (TaxKernel.K.«homeValue».int h 30000)) 30000
  let starCr : Int :=
    if !starEligBasic then 0
    else if TaxKernel.K.«nyStarCreditAmount».has h then
      if TaxKernel.K.«enhancedStar».bool h && !(senior && agi ≤ 110750) then 0
      else pos (TaxKernel.K.«nyStarCreditAmount».int h)
    else if TaxKernel.K.«schoolTaxRateBp».has h then
      divR .down (starBase * pos (TaxKernel.K.«schoolTaxRateBp».int h)) 10000
    else if TaxKernel.K.«schoolTaxRateMills».has h then
      divR .down (starBase * pos (TaxKernel.K.«schoolTaxRateMills».int h)) 1000
    else 0
  [charge .pit "New York State personal income tax" (chargeId := some (UsGlobal.ChargeIds.statePit .NY)) (if hasPtet then nyAgi else agi) (fun _ => ti) (fun _ => due) (credit := nonref + escc + care + eicUsed + rpt + tuitCr + nyPtetCr + starCr) (refundable := true) (level := .state)
    (statute := s!"N.Y. Tax Law § 601 (a)-(c) ({if y ≥ 2026 then "(vii), 2026" else "(vi), 2023-2025"} rates; {status}), § 601 (d-1) supplemental tax (IT-201-I 2025 / IT-2105-I 2026 worksheets), § 601 (e) (nonresidents), § 614 (standard deduction, (f) adjusted amounts), § 616 ($1,000 per dependent), § 620 (resident credit), § 606 (b) (household credit), (c) (child care, 2025), (c-1) (1-a) (Empire State child credit); § 612 (c) (3) (i), (3-a) and taxable social security subtracted (IT-201 lines 26, 27, 29), other § 612 modifications and § 606 (d) earned income credit (30 % of federal, less household credit; IT-215 2025), § 606 (e) real property tax credit (IT-214; heat-inclusion rent factors as input `nyAdjustedRent`, six-month residence not modelled) and (t) college tuition credit (IT-272; itemized-deduction alternative not modelled); (d) (6) noncustodial parent EIC (IT-209, input `nyNoncustodialParent`); STAR and other § 606 credits not modelled")] ++ mctmtCharges g ++ nyAdditionalCharges g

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

/-- N.Y. Tax Law § 801(a)(1) (tax.ny.gov/bus/mctmt/emp.htm, Updated July 2, 2026, sha256 cc70c38a4a23f3fd):
Per-zone MCTMT rate on quarterly payroll expense attributable to a single zone when total employer payroll
expense across the entire MCTD (Zone 1 + Zone 2) exceeds $312,500 ("Over $0 but not over $375,000":
0.055% eff. July 1, 2025 / 0.11% prior; "Over $375,000 but not over $437,500": 0.115% / 0.23%;
"Over $437,500 but not over $2,500,000": 0.60% Zone 1 / 0.34% Zone 2; "Over $2,500,000": 0.895% / 0.635%). -/
def mctmtZoneRate (newRules : Bool) (zone : Nat) (q : Int) : Int :=
  if q ≤ 0 then 0
  else if q ≤ 375000 then (if newRules then 55 else 110)
  else if q ≤ 437500 then (if newRules then 115 else 230)
  else if !newRules || q ≤ 2500000 then (if zone == 1 then 600 else 340)
  else (if zone == 1 then 895 else 635)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mctmtZoneRate true 1 450000 == 600
#guard mctmtZoneRate true 2 200000 == 55
#guard mctmtZoneRate true 1 200000 == 55
#guard mctmtZoneRate true 1 0 == 0

/-- N.Y. Tax Law § 800(b): employers exempt from MCTMT include U.S. agencies/instrumentalities, UN,
interstate compact agencies, federally chartered credit unions, household employers on household wages,
eligible schools/BOCES/public and free association libraries, and Zone 2 local government employers
(eff. July 1, 2025). Zone 1 local government employers stay at 0.60% above $2,500,000. -/
private def mctmtExemptEmployerTypes : List String :=
  ["usAgency", "unitedNations", "un", "interstateCompact", "federalCreditUnion", "householdEmployer",
   "eligibleSchool", "publicSchoolDistrict", "boces", "publicLibrary", "freeAssociationLibrary",
   "eligibleLibrary", "localGovZone2"]

def mctmtEmployerCharges (g : CanonGlobal) : List Charge :=
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  match c.getObjVal? TaxKernel.K.«nyMctmt».name with
  | .ok m =>
    let y := g.year
    -- N.Y. Tax Law § 801(a)(1) (tax.ny.gov/bus/mctmt/emp.htm, sha256 cc70c38a4a23f3fd):
    -- "To be subject to the MCTMT for the quarter, the employer must have payroll expense in the entire MCTD
    -- greater than $312,500." Combined Zone 1 + Zone 2 quarterly payroll (TY 2026).
    -- Conditions: year == 2026 (modelled); NYS-withholding employer (input context); z1Payroll/z2Payroll or
    -- z1Quarters/z2Quarters (modelled); statutory exempt employers & Zone 1/2 local gov rules (modelled).
    if y == 2026 && (TaxKernel.K.«z1Payroll».has m || TaxKernel.K.«z2Payroll».has m || TaxKernel.K.«z1Quarters».has m || TaxKernel.K.«z2Quarters».has m) then
      let empType := TaxKernel.K.«employerType».str m
      let isLocalGov := (["localGov", "localGovernment"] : List String).contains empType || TaxKernel.K.«localGovEmployer».bool m
      let baseExempt : Bool := TaxKernel.K.«statutoryExemptEmployer».bool m
        || (mctmtExemptEmployerTypes.filter (· != "localGovZone2")).contains empType
      if baseExempt then
        [flatCharge .sscEmployer "New York MCTMT (employer payroll)" 0 (level := .state)
          (statute := s!"N.Y. Tax Law § 800(b) (exempt employer: {if empType == "" then "statutoryExemptEmployer" else empType}); TY {y}")]
      else
        let readQs (k : String) (fb : String) : List Int :=
          match m.getObjVal? k with
          | .ok (.arr a) => a.toList.map (fun j => match j with | .num n => pos (numToInt n) | _ => 0)
          | _ =>
            if TaxKernel.K.«quarter».has m then [pos (intField m fb)]
            else List.replicate 4 (pos (intField m fb))
        let z1s := readQs "z1Quarters" "z1Payroll"
        let z2s := readQs "z2Quarters" "z2Payroll"
        let n := max z1s.length z2s.length
        let z1p := z1s ++ List.replicate (n - z1s.length) 0
        let z2p := z2s ++ List.replicate (n - z2s.length) 0
        let lgZ1 : Bool := isLocalGov || TaxKernel.K.«localGovZone1».bool m || empType == "localGovZone1"
        let lgZ2Ex : Bool := isLocalGov || empType == "localGovZone2"
        let taxes : List Int := (z1p.zip z2p).map fun (z1, z2) =>
          if z1 + z2 ≤ 312500 then 0
          else
            let r10 := mctmtZoneRate true 1 z1
            let r1 := if lgZ1 then min r10 600 else r10
            let r2 := if lgZ2Ex then 0 else mctmtZoneRate true 2 z2
            divR .down (z1 * r1) 100000 + divR .down (z2 * r2) 100000
        [flatCharge .sscEmployer "New York MCTMT (employer payroll)" (isum taxes) (level := .state)
          (statute := s!"N.Y. Tax Law § 801(a)(1)(C)/(D) (combined Zone 1 + Zone 2 quarterly payroll > $312,500; z1={z1p}, z2={z2p}: tax {taxes}); TY {y}")]
    else
    let county := TaxKernel.K.«county».str m 
    let zNum : Int := if TaxKernel.K.«zone».has m then TaxKernel.K.«zone».int m else if y == 2026 then TaxKernel.K.«mctdZone».int m else 0
    let zone : Nat :=
      if zNum == 1 || (["Bronx", "Kings", "New York", "Queens", "Richmond"] : List String).contains county then 1
      else if zNum == 2 || (["Dutchess", "Nassau", "Orange", "Putnam", "Rockland", "Suffolk", "Westchester"] : List String).contains county then 2
      else 0
    if zone == 0 then [] else
    let empType := if y == 2026 then TaxKernel.K.«employerType».str m else ""
    let isLocalGov := (["localGov", "localGovernment"] : List String).contains empType
    let isExempt : Bool := y == 2026 && (TaxKernel.K.«statutoryExemptEmployer».bool m
      || mctmtExemptEmployerTypes.contains empType || (isLocalGov && zone == 2))
    if isExempt then
      [flatCharge .sscEmployer "New York MCTMT (employer payroll)" 0 (level := .state)
        (statute := s!"N.Y. Tax Law § 800(b) (exempt employer: {if empType == "" then "statutoryExemptEmployer" else empType}, zone {zone}); TY {y}")]
    else
    let localGovZ1 : Bool := y == 2026 && zone == 1 && (TaxKernel.K.«localGovZone1».bool m || isLocalGov || empType == "localGovZone1")
    let exemptPay : Int :=
      if y == 2026 then
        pos (TaxKernel.K.«usAgencyPayroll».int m) + pos (TaxKernel.K.«unPayroll».int m) +
        pos (TaxKernel.K.«interstateCompactPayroll».int m) + pos (TaxKernel.K.«federalCreditUnionPayroll».int m) +
        pos (TaxKernel.K.«householdWages».int m) + pos (TaxKernel.K.«eligibleSchoolLibraryPayroll».int m)
      else 0
    let qs : List Int := match m.getObjVal? TaxKernel.K.«quarters».name with
      | .ok (.arr a) => a.toList.map (fun j => match j with | .num n => numToInt n | _ => 0)
      | _ =>
        if y == 2026 && TaxKernel.K.«quarter».has m then [pos (TaxKernel.K.«quarterlyPayroll».int m)]
        else List.replicate 4 (pos (TaxKernel.K.«quarterlyPayroll».int m))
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
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  match c.getObjVal? TaxKernel.K.«nyPtet».name with
  | .ok m =>
    -- N.Y. Tax Law § 862(c)-(d) (2026): electing resident S corporation (all shareholders NY residents) includes
    -- all items of income/gain/loss/deduction (worldwide); electing standard S corporation includes NY-source share.
    let sCorpMode : Bool := g.year ≥ 2026 && TaxKernel.K.«sCorp».bool m && pos (TaxKernel.K.«taxableIncome».int m) == 0 && pos (TaxKernel.K.«income».int m) > 0
    let elected : Bool :=
      if sCorpMode && (m.getObjVal? TaxKernel.K.«elected».name).toOption.isNone then true else TaxKernel.K.«elected».bool m
    let ti : Int :=
      if sCorpMode then
        let inc := pos (TaxKernel.K.«income».int m)
        if TaxKernel.K.«allShareholdersNyResidents».bool m then inc
        else divR .down (inc * min 100 (pos (TaxKernel.K.«nySourceSharePct».int m))) 100
      else pos (TaxKernel.K.«taxableIncome».int m)
    let st : Int :=
      if ti ≤ 2000000 then divR .down (ti * 685) BP
      else if ti ≤ 5000000 then 137000 + divR .down ((ti - 2000000) * 965) BP
      else if ti ≤ 25000000 then 426500 + divR .down ((ti - 5000000) * 1030) BP
      else 2486500 + divR .down ((ti - 25000000) * 1090) BP
    let city : Int := if elected && TaxKernel.K.«nycElected».bool m then divR .down (pos (TaxKernel.K.«nycTaxableIncome».int m) * 3876) 100000 else 0
    (if !elected then [] else
      [flatCharge .cit "New York pass-through entity tax" st (level := .state)
        (statute := s!"N.Y. Tax Law §§ 861 (annual election), 862(a),(c)-(d) ({if sCorpMode then (if TaxKernel.K.«allShareholdersNyResidents».bool m then "electing resident S corp worldwide" else "electing standard S corp NY-source") ++ " " else ""}pass-through entity taxable income {ti})")])
    ++ (if city == 0 then [] else
      [flatCharge .cit "New York City pass-through entity tax" city (level := .local)
        (statute := "N.Y. Tax Law §§ 868 (election with the art. 24-A election), 869 (3.876 %)")])
  | _ =>
    -- N.Y. Tax Law §§ 860(h)(2)-(3), 861, 862 (2025-2026): electing resident S corporation includes all
    -- shareholder items (worldwide income); electing standard S corporation includes NY-source share.
    if (g.year == 2025 || g.year == 2026) && TaxKernel.K.«usState».str c == "NY" && TaxKernel.K.«sCorp».bool c
      && ((c.getObjVal? TaxKernel.K.«allShareholdersNyResidents».name).toOption.isSome
          || (c.getObjVal? TaxKernel.K.«nySourceSharePct».name).toOption.isSome) then
      let inc := pos (TaxKernel.K.«income».int c)
      let resScorp := TaxKernel.K.«allShareholdersNyResidents».bool c
      let pct := max 0 (min 100 (TaxKernel.K.«nySourceSharePct».int c 100))
      let ti := if resScorp then inc else divR .halfUp (inc * pct) 100
      let st : Int :=
        if ti ≤ 2000000 then divR .down (ti * 685) BP
        else if ti ≤ 5000000 then 137000 + divR .down ((ti - 2000000) * 965) BP
        else if ti ≤ 25000000 then 426500 + divR .down ((ti - 5000000) * 1030) BP
        else 2486500 + divR .down ((ti - 25000000) * 1090) BP
      [flatCharge .cit "New York pass-through entity tax" st (level := .state)
        (statute := s!"N.Y. Tax Law §§ 860(h)(2)-(3), 861, 862 ({if resScorp then "electing resident S corporation" else "electing standard S corporation"}, taxable income {ti}); TY {g.year}")]
    else []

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
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  match c.getObjVal? TaxKernel.K.«ny9A».name with
  | .ok m =>
    let y := g.year
    let rec' := pos (TaxKernel.K.«nyReceipts».int m)
    let sCorp := TaxKernel.K.«sCorp».bool m
    let bib := pos (TaxKernel.K.«businessIncomeBase».int m)
    let a : Int := divR .down (bib * (if bib > 5000000 && y ≥ 2021 && y ≤ 2029 then 725 else 650)) BP
    let b : Int := if TaxKernel.K.«smallBusiness».bool m || y ≥ 2030 then 0 else min 5000000 (divR .down (pos (TaxKernel.K.«capitalBase».int m) * 1875) 1000000)
    let tax : Int := if sCorp then fdmS rec' else max a (max b (fdmC rec'))
    let county := TaxKernel.K.«county».str m
    let inMctd : Bool := (["Bronx", "Kings", "New York", "Queens", "Richmond", "Dutchess", "Nassau", "Orange", "Putnam",
      "Rockland", "Suffolk", "Westchester"] : List String).contains county
    let share : Int := TaxKernel.K.«mctdShareBp».int m (if inMctd then 10000 else 0)
    let mta : Int := if sCorp || y < 2024 then 0 else divR .down (tax * min 10000 (pos share) * 30) 1000000
    [flatCharge .cit "New York corporation franchise tax (art. 9-A)" tax (level := .state)
      (statute := s!"N.Y. Tax Law § 210 (1) {if sCorp then "(B), (d) (1) (A) (S corporation fixed dollar minimum)" else s!"(A): highest of (a) {a}, (b) {b}, (d) (1) (D) {fdmC rec'}"}; New York receipts {rec'}")]
    ++ (if mta == 0 then [] else
      [flatCharge .cit "New York MTA business tax surcharge (§ 209-B)" mta (level := .state)
        (statute := s!"N.Y. Tax Law § 209-B (1) (a): 30 % of the art. 9-A tax attributable to the MCTD ({share} bp)")])
  | _ => []

def companyCharges (g : CanonGlobal) : List Charge := mctmtEmployerCharges g ++ ptetCharges g ++ art9aCharges g ++ nyArt9And33ChargesFrom g.year (g.raw.getObjValD TaxKernel.K.«company».name)

/-- Tax Law art. 31 real estate transfer taxes on a household's conveyance: purchases[] with `kind` "realEstate", `region`
"NY" or "NYC" (a city of one million or more), `amount` (consideration), `residential`, `nyRole` ("grantee", the default,
or "grantor"). § 1402 (a) (grantor): $2 for each $500 or fractional part when the consideration exceeds $500, plus (2)
$1.25 for each $500 in the city when residential consideration is $3,000,000 or more or other $2,000,000 or more.
§ 1402-a (grantee): 1 % of residential consideration of $1,000,000 or more. § 1402-b (grantee, city): 0.25 % / 0.5 % /
1.25 % / 2.25 % / 2.5 % / 2.75 % / 2.9 % of residential consideration of 2, 3, 5, 10, 15, 20, 25 million or more. REIT
transfers (§ 1402 (b)) and the lien exclusion are not modelled. -/
def transferCharges (g : CanonGlobal) : List Charge :=
  let ps : List Json := match g.raw.getObjValD TaxKernel.K.«purchases».name with | .arr a => a.toList | _ => []
  ps.zipIdx.flatMap fun (p, i) =>
    let reg := TaxKernel.K.«region».str p
    if TaxKernel.K.«kind».str p != "realEstate" || !(reg == "NY" || reg == "NYC") then [] else
    let c := pos (TaxKernel.K.«amount».int p)
    let city := reg == "NYC"
    let res := TaxKernel.K.«residential».bool p
    let units := (c + 499) / 500
    if TaxKernel.K.«nyRole».str p == "grantor" then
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
