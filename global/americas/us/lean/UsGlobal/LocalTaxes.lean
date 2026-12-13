import UsGlobal.TableAnchorsGa
import UsGlobal.NyPit
import TaxKernel.Keys
import TaxKernel.KeyRead
import UsGlobal.ChargeIds
/-!
# US local income taxes: New York City resident personal income tax, Yonkers resident income tax surcharge
(usbaws1, 30 Nov 2026)

Official text read (tax.ny.gov, which publishes the rate schedules of N.Y. Tax Law § 1304 / NYC Admin. Code
§ 11-1701 and the credits of Tax Law §§ 1310, 1321):
- Instructions for Form IT-201, 2025 (tax.ny.gov/pdf/current_forms/it/it201i.pdf, read 2026-11-30): line 47 "New York
  City taxable income" = line 38 (New York taxable income). NYC tax rate schedule: married filing jointly "$0 $21,600
  3.078% of taxable income", "$21,600 $45,000 $665 plus 3.762% of the excess over $21,600", "$45,000 $90,000 $1,545
  plus 3.819% of the excess over $45,000", "$90,000 ... $3,264 plus 3.876%"; single / separate 12,000 / 25,000 / 50,000
  with $369 / $858 / $1,813; head of household 14,400 / 30,000 / 60,000 with $443 / $1,030 / $2,176.
  NYC household credit (line 48; not for a taxpayer who can be claimed as a dependent), by federal AGI: Table 4
  (single) $15 to $10,000, $10 to $12,500; Table 5 (joint, head of household) per exemption $30 to $15,000, $25 to
  $17,500, $15 to $20,000, $10 to $22,500; Table 6 (separate) $15 / $13 / $8 / $5 per exemption.
  NYC school tax credit (fixed amount, line 69; income $250,000 or less, not a dependent): $63 single, separate, head
  of household; $125 joint. NYC school tax credit (rate reduction amount, line 69a; income $500,000 or less): joint
  0.171 % of NYC taxable income to $21,600, then $37 plus 0.228 % of the excess; single / separate $21 over $12,000;
  head of household $25 over $14,400. Both are refundable.
  Yonkers resident income tax surcharge worksheet: New York State tax after the listed credits times 16.75 %.
- Instructions for Form IT-2105, 2026 estimated tax (read 2026-11-30): the 2026 NYC rate schedule is the same as above
  (3.078 / 3.762 / 3.819 / 3.876 % on the same brackets); line 22a "the current rate for Yonkers is 16.75%".
Not modelled: Yonkers nonresident earnings tax (Form Y-203 instructions not reachable, 404), NYC UBT, NYC credits
other than those listed, part-year residence, § 612 modifications (NY taxable income as in UsGlobal/NyPit.lean).

| Key (household) | Meaning |
|---|---|
| `usState` = "NY" and `city` ("New York", "New York City", "NYC", "Yonkers") or `county` (Bronx, Kings, New York, Queens, Richmond) | place of residence |
| `nycResident`, `yonkersResident` (default `nyResident`, default true) | resident of the city |
-/
namespace UsGlobal.LocalTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def hr (g : CanonGlobal) : Json := g.household.raw
def yearOk (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

/-- federal AGI proxy, the same sum as `UsGlobal.States.gross` (which imports this module). -/
def agiOf (g : CanonGlobal) : Int :=
  g.household.gross + pos (TaxKernel.K.«retirementIncome».int (hr g)) + isum (g.incomes.map (·.amount))

/-- rows (over, tax at that point, rate in thousandths of a per cent, per 100,000) -/
def tblK (rows : List (Int × Int × Int)) (ti : Int) : Int :=
  let r := (rows.filter (fun (lo, _, _) => lo ≤ ti)).getLastD (0, 0, 0)
  r.2.1 + divR .down ((ti - r.1) * r.2.2) 100000

/-- NYC Admin. Code § 11-1701 (Tax Law § 1304) schedule as published for 2025 (IT-201-I) and 2026 (IT-2105-I). -/
def nycTax (status : String) (ti : Int) : Int :=
  if status == "MFJ" then tblK [(0, 0, 3078), (21600, 665, 3762), (45000, 1545, 3819), (90000, 3264, 3876)] ti
  else if status == "HOH" then tblK [(0, 0, 3078), (14400, 443, 3762), (30000, 1030, 3819), (60000, 2176, 3876)] ti
  else tblK [(0, 0, 3078), (12000, 369, 3762), (25000, 858, 3819), (50000, 1813, 3876)] ti

/-- NYC household credit, IT-201-I Tables 4-6 (by federal AGI; per exemption for joint / head of household / separate). -/
def nycHouseholdCredit (status : String) (nEx agi : Int) : Int :=
  if status == "S" then (if agi ≤ 10000 then 15 else if agi ≤ 12500 then 10 else 0)
  else if status == "MFS" then nEx * (if agi ≤ 15000 then 15 else if agi ≤ 17500 then 13 else if agi ≤ 20000 then 8 else if agi ≤ 22500 then 5 else 0)
  else nEx * (if agi ≤ 15000 then 30 else if agi ≤ 17500 then 25 else if agi ≤ 20000 then 15 else if agi ≤ 22500 then 10 else 0)

/-- NYC school tax credit, rate reduction amount (line 69a). -/
def nycRateReduction (status : String) (ti : Int) : Int :=
  let (lo, base) : Int × Int := if status == "MFJ" then (21600, 37) else if status == "HOH" then (14400, 25) else (12000, 21)
  if ti ≤ lo then divR .down (pos ti * 171) 100000 else base + divR .down ((ti - lo) * 228) 100000

def isNyc (h : Json) : Bool :=
  (["New York", "New York City", "NYC"] : List String).contains (TaxKernel.K.«city».str h)
  || (TaxKernel.K.«city».str h == "" && (["Bronx", "Kings", "New York", "Queens", "Richmond"] : List String).contains (TaxKernel.K.«county».str h))

def nyStatus (g : CanonGlobal) : String :=
  let h := hr g
  let hh := g.household
  let mfs : Bool := TaxKernel.K.«filingStatus».str h == "MFS" || (hh.married && hh.adults.length < 2)
  if mfs then "MFS" else if hh.married then "MFJ" else if !hh.children.isEmpty then "HOH" else "S"

/-- NY taxable income as UsGlobal/NyPit.lean computes it (§ 614 standard deduction, § 616 dependent exemptions). -/
def nyTi (g : CanonGlobal) (status : String) (agi : Int) : Int :=
  let h := hr g
  let std : Int := if TaxKernel.K.«claimedAsDependent».bool h then 3100
    else if status == "MFJ" then 16050 else if status == "HOH" then 11200 else 8000
  pos (agi - std - 1000 * g.household.children.length)

/-- N.Y. Tax Law § 1310(f) / Form IT-215-I (fetched 2026-12-04): NYC earned income credit rate in basis points (per 10,000)
as a function of NYAGI: 30% (<$5,000), phased down by 0.002% per $1 over $4,999 to 25% ($7,500-$14,999), 20% ($17,500-$19,999),
15% ($22,500-$39,999), and 10% (≥$42,500). -/
def nycEicRateBp (agi : Int) : Int :=
  if agi < 5000 then 3000
  else if agi < 7500 then 3000 - divR .halfUp ((agi - 4999) * 2) 10
  else if agi < 15000 then 2500
  else if agi < 17500 then 2500 - divR .halfUp ((agi - 14999) * 2) 10
  else if agi < 20000 then 2000
  else if agi < 22500 then 2000 - divR .halfUp ((agi - 19999) * 2) 10
  else if agi < 40000 then 1500
  else if agi < 42500 then 1500 - divR .halfUp ((agi - 39999) * 2) 10
  else 1000

/-- N.Y. Tax Law § 1310(g) / Form IT-216-I (fetched 2026-12-04): NYC child and dependent care credit for
households with FAGI ≤ $30,000 and qualifying child under age 4 (up to 75% of NYS child care credit attributable to under-4 expenses,
phased down from 73.5% at $25,001 by 3% per $200 to 0% over $30,000). -/
def nycChildCareCreditFull (g : CanonGlobal) (status : String) (agi : Int) : Int :=
  let h := hr g
  let exp := pos (TaxKernel.K.«childCareExpenses».int h)
  let hasUnder4 := g.household.children.any (fun c => c.age < 4) || TaxKernel.K.«nycChildCareExpensesUnder4».int h > 0
  if agi > 30000 || exp ≤ 0 || !hasUnder4 || status == "MFS" then 0 else
  let filers := if g.household.married then g.household.adults.take 2 else g.household.adults.take 1
  let earns : List Int := filers.map (fun a => pos (a.wages + a.selfEmployment))
  let lowEarn : Int := earns.foldl min (earns.headD 0)
  let nQual : Nat := (g.household.children.filter (fun c => c.age < 13)).length
  let nysCare := divR .down (NyPit.fedCare2025 agi exp nQual lowEarn * NyPit.nyCarePctBp agi) 10000
  let u4Bp : Int :=
    match h.getObjVal? TaxKernel.K.«nycChildCareExpensesUnder4».name with
    | .ok _ => min 10000 (divR .halfUp (pos (TaxKernel.K.«nycChildCareExpensesUnder4».int h) * 10000) exp)
    | _ => 10000
  let limPermille : Int :=
    if agi ≤ 25000 then 750
    else max 0 (735 - 30 * ((agi - 25001) / 200))
  divR .down (divR .down (nysCare * u4Bp) 10000 * limPermille) 1000

def nycCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if !yearOk g || TaxKernel.K.«usState».str h != "NY" || !isNyc h then [] else
  let pyMonthsRaw : Int := TaxKernel.K.«nycPartYearMonths».int h (TaxKernel.K.«nycMonths».int h 0)
  let isPartYear : Bool := g.year == 2026 && pyMonthsRaw ≥ 1 && pyMonthsRaw ≤ 11
  let isFullRes : Bool := !isPartYear && TaxKernel.K.«nycResident».bool h (TaxKernel.K.«nyResident».bool h (TaxKernel.K.«resident».bool h true))
  if !isFullRes && !isPartYear then [] else
  -- Tax Law § 1304-B / NYC Admin. Code § 11-1712: the city AGI is the state § 612 AGI, with IRA distributions (usbaws7)
  let agi := agiOf g + isum ((match h.getObjValD TaxKernel.K.«adults».name with | .arr a => a.toList | _ => []).map (fun a => pos (TaxKernel.K.«iraDistributions».int a)))
  let status := nyStatus g
  let dep := TaxKernel.K.«claimedAsDependent».bool h
  let nEx : Int := (if status == "MFJ" then 2 else 1) + g.household.children.length
  if isPartYear then
    -- N.Y. Tax Law art. 30 / NYC Admin. Code § 11-1754 / Form IT-360.1 (fetched 2026-12-04): part-year NYC resident PIT (TY 2026)
    let m := pyMonthsRaw
    let nycAgi : Int :=
      match h.getObjVal? TaxKernel.K.«nycSourceIncome».name with
      | .ok _ => pos (TaxKernel.K.«nycSourceIncome».int h)
      | _ => divR .halfUp (agi * m) 12
    let stdFull : Int := if dep then 3100 else if status == "MFJ" then 16050 else if status == "HOH" then 11200 else 8000
    let stdPr := divR .halfUp (stdFull * m) 12
    let exPr := divR .halfUp (1000 * g.household.children.length * m) 12
    let ti := pos (nycAgi - stdPr - exPr)
    let tax := nycTax status ti
    let hhc := if dep then 0 else min tax (divR .halfUp (nycHouseholdCredit status nEx agi * m) 12)
    let fixed := if dep || agi > 250000 then 0 else divR .halfUp ((if status == "MFJ" then 125 else 63) * m) 12
    let rr := if agi > 500000 then 0 else nycRateReduction status ti
    let ratioBp : Int := if agi ≤ 0 then 0 else min 10000 (divR .halfUp (nycAgi * 10000) agi)
    let fedE : Int := pos ((NyPit.fedEitc? g g.raw).getD 0)
    let nycEic : Int := if fedE ≤ 0 then 0 else divR .down (divR .down (fedE * nycEicRateBp agi) 10000 * ratioBp) 10000
    let careFull := nycChildCareCreditFull g status agi
    let careNonref := min (pos (tax - hhc)) careFull
    let careRef := divR .down ((careFull - careNonref) * ratioBp) 10000
    let careCr := careNonref + careRef
    [charge .pit "New York City part-year resident personal income tax" nycAgi (fun _ => ti) (fun _ => tax)
      (credit := hhc + fixed + rr + nycEic + careCr) (refundable := true) (level := .local)
      (statute := s!"NYC Admin. Code §§ 11-1701, 11-1754 / N.Y. Tax Law §§ 1304, 1310(e)-(g) (Form IT-360.1, {m}/12 months; {status}; NYC household, school, EIC, child care credits); {g.year}")]
  else
    let ti := nyTi g status agi
    let tax := nycTax status ti
    let hhc := if dep then 0 else min tax (nycHouseholdCredit status nEx agi)
    let fixed := if dep || agi > 250000 then 0 else (if status == "MFJ" then 125 else 63)
    let rr := if agi > 500000 then 0 else nycRateReduction status ti
    -- N.Y. Tax Law §§ 1310(f) (NYC EIC, IT-215-I) and 1310(g) (NYC child care credit, IT-216-I), strictly TY 2026
    let fedE : Int := if g.year != 2026 then 0 else pos ((NyPit.fedEitc? g g.raw).getD 0)
    let nycEic : Int := if g.year != 2026 || fedE ≤ 0 then 0 else divR .down (fedE * nycEicRateBp agi) 10000
    let careCr : Int := if g.year != 2026 then 0 else nycChildCareCreditFull g status agi
    [charge .pit "New York City resident personal income tax" agi (fun _ => ti) (fun _ => tax)
      (credit := hhc + fixed + rr + nycEic + careCr) (refundable := true) (level := .local)
      (statute := s!"NYC Admin. Code § 11-1701 / N.Y. Tax Law § 1304 (rates as published in IT-201-I 2025 and IT-2105-I 2026; {status}); NYC household credit (IT-201-I Tables 4-6); NYC school tax credit, fixed amount and rate reduction amount (Tax Law § 1310 (e), IT-201-I lines 69, 69a); NYC EIC § 1310(f) and child care credit § 1310(g) (2026); {g.year}")]

def yonkersCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if !yearOk g || TaxKernel.K.«usState».str h != "NY" || TaxKernel.K.«city».str h != "Yonkers" then [] else
  let isYonkersRes : Bool := TaxKernel.K.«yonkersResident».bool h (TaxKernel.K.«nyResident».bool h (TaxKernel.K.«resident».bool h true)) && !TaxKernel.K.«nonresident».bool h
  if isYonkersRes then
    let agi := agiOf g
    let nys : Int := isum ((NyPit.charges g agi).filter (fun c => c.isId (UsGlobal.ChargeIds.statePit .NY)) |>.map (fun c => pos c.due))
    [charge .pit "Yonkers resident income tax surcharge" nys id (fun x => divR .down (x * 1675) 10000) (level := .local)
      (statute := s!"N.Y. Tax Law § 1321 (Yonkers resident income tax surcharge, 16.75 % of the net state tax as in the IT-201-I 2025 worksheet and IT-2105-I 2026 line 22a); {g.year}")]
  else if g.year != 2026 then []
  else
    -- N.Y. Tax Law art. 30-B § 1340 / Form Y-203 & Y-203-I (fetched 2026-12-04): Yonkers nonresident earnings tax,
    -- 0.5% (.005) on wages + net self-employment earnings from Yonkers less START-UP NY wages and monthly prorated
    -- exclusion ($3,000 if ≤$10,000; $2,000 if $10,001-$20,000; $1,000 if $20,001-$30,000; $0 if >$30,000).
    let w : Int :=
      match h.getObjVal? TaxKernel.K.«yonkersWages».name with
      | .ok _ => pos (TaxKernel.K.«yonkersWages».int h)
      | _ => isum (g.household.adults.map (fun a => pos a.wages))
    let se : Int :=
      match h.getObjVal? TaxKernel.K.«yonkersSelfEmployment».name with
      | .ok _ => pos (TaxKernel.K.«yonkersSelfEmployment».int h)
      | _ => isum (g.household.adults.map (fun a => pos a.selfEmployment))
    let su : Int := pos (TaxKernel.K.«startupNyWages».int h)
    let earn : Int := pos (w + se - su)
    if earn ≤ 0 then [] else
    let m : Int := min 12 (max 1 (TaxKernel.K.«yonkersNonresidentMonths».int h 12))
    let excl : Int :=
      if earn > 30000 then 0
      else if earn ≤ 10000 then divR .halfUp (3000 * m) 12
      else if earn ≤ 20000 then divR .halfUp (2000 * m) 12
      else divR .halfUp (1000 * m) 12
    let taxable := pos (earn - excl)
    let due := divR .down (taxable * 5) 1000
    [charge .pit "Yonkers nonresident earnings tax" earn (fun _ => taxable) (fun _ => due) (level := .local)
      (statute := s!"N.Y. Tax Law art. 30-B § 1340 / Form Y-203 (2026): 0.5% on Yonkers nonresident earnings ({earn}) less exclusion ({excl} for {m} mo)")]

/-! ## Oregon local personal income taxes (usbaws1, 30 Nov 2026)
Official text read:
- Multnomah County Code ch. 11 (Preschool for All personal income tax), supplement S-1 2024, multco.us file
  preschool_for_all_personal_income_tax_code (fetched 2026-11-30T16:08Z, sha256 3399815bf9156630...).
  § 11.512 (A) "A tax of 1.5% is imposed on the entire Oregon taxable income over $200,000 for joint filers and
  $125,000 for single filers on every Resident ..., and upon that taxable income derived from sources within Multnomah
  County over $200,000 if filing jointly and $125,000 if filing singly of every Nonresident"; (B) "An additional tax of
  1.5% is imposed on the entire Oregon taxable income over $400,000 if filing jointly and $250,000 if filing singly";
  (C) joint return for married filing jointly, head of household, qualifying surviving spouse.
  § 11.510 TAXABLE INCOME "Taxable income under Oregon State law before any credits or exemptions".
  2026: § 11.512 (A) as codified says "On January 1, 2026, the tax imposed will be increased by 0.8%"; the tax
  administrator (portland.gov/revenue/personal-tax, fetched 2026-11-30T16:06Z, sha256 7f36d722a7e63a9a...) says "The
  rate will increase by 0.8% in 2028". The amending ordinance is not held: 2026 is modelled at 1.5 % / 3 %, flagged
  for a person to confirm.
- Metro Supportive Housing Services tax (Metro Code 7.05 / 7.06; code text on ecode360 refused, 403): Metro
  Administrative Rules complete (oregonmetro.gov, 2026-07-16, sha256 7c3a19e2cf3cf79e...): AR 7.06-1030 "an
  exemption of $125,000 for single filers and $200,000 for joint filers"; AR 7.06-1095 taxable income of a resident
  "is Oregon Taxable Income per the Oregon personal income tax return"; examples at 1 % ("$40,000 * 1%").
  2026 indexed thresholds: tax administrator page above, table "2026 $128,000 $205,000" (single includes married
  filing separately; joint includes married filing jointly, head of household, qualifying surviving spouse).
Base: the model has no Oregon state income tax (ORS ch. 316), so Oregon taxable income is the household input
`oregonTaxableIncome` (or `taxableIncome`); without it the base is federal AGI less the Oregon standard deduction
(OR-40 instructions 2025, Table 5: $2,835 single / separate, $5,670 joint / QSS, $4,560 head of household; the 2026
amounts are unread and the 2025 amounts are carried) less the household input `federalIncomeTax` limited to the 2025
federal tax subtraction limit ($8,500; $4,250 separate; phased out by AGI as in the OR-40 2025 table).
Nonresidents (`resident` false, or `multnomahResident` / `metroResident` false): Multnomah- or Metro-source income
(`multnomahSourcedIncome`, `metroSourcedIncome`). Not modelled: part-year proration (§ 11.526, AR 7.06-1100),
the credit for tax paid to another state (§ 11.528), the pass-through deduction (§ 11.524), age 65 / blind additions.
-/

def orJoint (g : CanonGlobal) : Bool :=
  let h := hr g
  let fs := TaxKernel.K.«filingStatus».str h
  if fs == "MFS" || fs == "S" then false
  else fs == "MFJ" || fs == "HOH" || fs == "QSS" || TaxKernel.K.«married».bool h g.household.married
    || (!g.household.married && !g.household.children.isEmpty)

/-- OR-40 2025 federal tax liability subtraction limit by AGI (Table in the line 12 instructions). -/
def orFedSubLimit (joint mfs : Bool) (agi : Int) : Int :=
  if mfs then (if agi < 125000 then 4250 else if agi < 145000 then 4250 - 850 * ((agi - 125000) / 5000 + 1) else 0)
  else
  let lo : Int := if joint then 250000 else 125000
  let step : Int := if joint then 10000 else 5000
  if agi < lo then 8500 else if agi ≥ lo + 4 * step then 0 else 8500 - 1700 * ((agi - lo) / step + 1)

def orTaxableIncome (g : CanonGlobal) : Int :=
  let h := hr g
  let given := TaxKernel.K.«oregonTaxableIncome».int h (TaxKernel.K.«taxableIncome».int h (-1))
  if given ≥ 0 then given else
  let agi := agiOf g
  let mfs := TaxKernel.K.«filingStatus».str h == "MFS"
  let joint := orJoint g
  let std : Int := if mfs then 2835 else if TaxKernel.K.«filingStatus».str h == "HOH" || (!g.household.married && !g.household.children.isEmpty) then 4560
    else if joint then 5670 else 2835
  pos (agi - std - min (pos (TaxKernel.K.«federalIncomeTax».int h)) (orFedSubLimit joint mfs agi))

def isMultnomah (h : Json) : Bool :=
  TaxKernel.K.«usState».str h == "OR" && (TaxKernel.K.«county».str h == "Multnomah" || TaxKernel.K.«county».str h == "Multnomah County")

def isMetro (h : Json) : Bool :=
  TaxKernel.K.«usState».str h == "OR" && (TaxKernel.K.«district».str h == "PortlandMetro" || TaxKernel.K.«district».str h == "Metro"
    || TaxKernel.K.«metroDistrict».bool h || TaxKernel.K.«metroResident».bool h)

def multPfaCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if !yearOk g || !isMultnomah h then [] else
  let res := TaxKernel.K.«multnomahResident».bool h (TaxKernel.K.«resident».bool h true)
  -- Multnomah County Code § 11.504 (portland.gov/revenue/personal-tax, fetched 2026-12-04):
  -- "if you were not a resident of Multnomah County during the year but you earned income in Multnomah County or received income from Multnomah County sources"
  let ms := pos (TaxKernel.K.«multnomahSourcedIncome».int h)
  let base := if res then orTaxableIncome g else if ms > 0 then ms else if g.year == 2026 then pos (TaxKernel.K.«countySourceIncome».int h) else 0
  let joint := orJoint g
  let t1 : Int := if joint then 200000 else 125000
  let t2 : Int := if joint then 400000 else 250000
  let tx : Int → Int := fun ti => divR .down (pos (ti - t1) * 15) 1000 + divR .down (pos (ti - t2) * 15) 1000
  if tx base == 0 then [] else
  [charge .pit "Multnomah County Preschool for All personal income tax" base (fun ti => pos (ti - t1)) (fun _ => tx base)
    (level := .local)
    (statute := s!"Multnomah County Code § 11.512 (A), (B) (1.5 % over {t1}, additional 1.5 % over {t2}; {if res then "resident, Oregon taxable income § 11.510" else "nonresident, Multnomah-source income"}){if g.year == 2026 then "; 2026 rate per the tax administrator (increase deferred to 2028), codified text says +0.8 % from 1 Jan 2026: to confirm" else ""}; {g.year}")]

def metroShsCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if !yearOk g || !isMetro h then [] else
  let res := TaxKernel.K.«metroResident».bool h (TaxKernel.K.«resident».bool h true)
  let base := if res then orTaxableIncome g else pos (TaxKernel.K.«metroSourcedIncome».int h)
  let joint := orJoint g
  let ex : Int := if g.year == 2026 then (if joint then 205000 else 128000) else (if joint then 200000 else 125000)
  let tax := divR .down (pos (base - ex)) 100
  if tax == 0 then [] else
  [charge .pit "Metro supportive housing services personal income tax" base (fun ti => pos (ti - ex)) (fun _ => tax)
    (level := .local)
    (statute := s!"Metro Code 7.05 / 7.06; Metro Administrative Rules 7.06-1030 (exemption {ex}{if g.year == 2026 then ", 2026 indexed amount as published by the tax administrator" else ""}), 7.06-1095; 1 %; {if res then "resident, Oregon taxable income" else "nonresident, Metro-source income"}; {g.year}")]


/-! ## Seattle payroll expense tax (City of Seattle, Washington, municipal), company rows

SMC ch. 5.38 (Ord 126108, as amended by Ord 126309 and the Nov 2023 ordinance), as published by the City of Seattle
Office of City Finance, https://www.seattle.gov/city-finance/business-taxes-and-licenses/seattle-taxes/payroll-expense-tax
(read 30 Nov 2026, sha256 1d82e2b8ab796e8295e8b6dcb0228cf95bfadfc4b9c9baaac58dfe3ed18a8278). Thresholds as indexed under
SMC 5.38.070 and published there for each year:
- SMC 5.38.030 / 5.38.040.A.1: "2025 $8,837,302 or more in 2024 $189,371 or more in 2025";
  "2026 $9,074,409 or more in 2025 $194,452 or more in 2026".
- Tiers (payroll expense of the business): 2025 below $126,247,176 / to $1,262,471,758 / above;
  2026 below $129,634,413 / to $1,296,344,132 / above.
- Rates by employee annual compensation: 0.746 % / 0.746 % / 1.492 % from the lower threshold to 504,988.99 (2025),
  518,537.99 (2026); 1.811 % / 2.024 % / 2.557 % at 504,989 (2025), 518,538 (2026) or more.
- SMC 5.38.040: "Grocery businesses. Those businesses in which at least 70 percent of their gross sales is exempt from
  retail sales tax" (input `groceryExemptSalesPct`); businesses "preempted from taxation by cities" (insurance, fuel-only,
  liquor-only, government; input flag `preempted`); contractor pay already in another business's payroll expense is left
  out by the caller (input flag, not modelled beyond the employee list). Non-profit entities are subject.
- SMC 5.38.045: non-profit healthcare entity deduction, "$194,452 to $518,537.99" (2026), "$189,371 to $504,988.99" (2025),
  extended "through December 31, 2026" (input flag `nonprofitHealthcare`).
Inputs (company object, key `seattlePet`, or the same fields directly on the company with `city` = "Seattle"):
`priorYearPayroll`, `employees` (list of annual Seattle compensations) or `employeeComp`, `seattlePayroll`
(default: the sum of the list). Annual liability only; quarterly filing is not modelled. -/

/-- (prior-year threshold, employee threshold, upper band start, tier-2 start, tier-3 start) -/
def hasK (j : Json) (k : String) : Bool := match j.getObjVal? k with | .ok _ => true | .error _ => false

def petParams (y : Nat) : Int × Int × Int × Int × Int :=
  if y == 2026 then (9074409, 194452, 518538, 129634413, 1296344132)
  else (8837302, 189371, 504989, 126247176, 1262471758)

/-- rate in units of 1/100,000 for an employee of compensation `c` in a business with payroll `p` -/
def petRate (y : Nat) (p c : Int) : Int :=
  let (_, lo, hi, t2, t3) := petParams y
  let tier : Nat := if p ≥ t3 then 3 else if p ≥ t2 then 2 else 1
  if c < lo then 0
  else if c < hi then (if tier == 3 then 1492 else 746)
  else (if tier == 3 then 2557 else if tier == 2 then 2024 else 1811)

def petTax (y : Nat) (prior : Int) (pay : Int) (emps : List Int) (grocPct : Int) (preempt npHealth : Bool) : Int :=
  let (thr, lo, hi, _, _) := petParams y
  if prior < thr || grocPct ≥ 70 || preempt then 0 else
  let taxed := emps.filter (fun c => !(npHealth && y ≤ 2026 && c ≥ lo && c < hi))
  divR .halfUp (isum (taxed.map (fun c => c * petRate y pay c))) 100000

def seattlePetCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || !yearOk g then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let o := if TaxKernel.K.«seattlePet».hasEntry c then c.getObjValD TaxKernel.K.«seattlePet».name
    else if TaxKernel.K.«city».str c == "Seattle" && TaxKernel.K.«priorYearPayroll».hasEntry c then c else Json.null
  if o == Json.null then [] else
  let listed := match o.getObjValD TaxKernel.K.«employees».name with
    | .arr a => a.toList.map (fun j => match j with | .num n => numToInt n | _ => 0)
    | _ => []
  let emps := if listed.isEmpty && TaxKernel.K.«employeeComp».hasEntry o then [TaxKernel.K.«employeeComp».int o] else listed
  let pay := TaxKernel.K.«seattlePayroll».int o (isum emps)
  let prior := TaxKernel.K.«priorYearPayroll».int o
  let y := g.year
  let tax := petTax y prior pay emps (TaxKernel.K.«groceryExemptSalesPct».int o) (TaxKernel.K.«preempted».bool o) (TaxKernel.K.«nonprofitHealthcare».bool o)
  let (thr, lo, hi, _, _) := petParams y
  [flatCharge .payroll "Seattle payroll expense tax" tax (level := .local) (bearer := .entity) (base := pay)
    (statute := s!"SMC 5.38.030, 5.38.040, 5.38.045, 5.38.070; City of Seattle, WA, municipal; {y}; prior-year Seattle payroll threshold {thr}, employee compensation bands {lo}-{hi - 1} and {hi}+{if TaxKernel.K.«nonprofitHealthcare».bool o then "; non-profit healthcare deduction of the lower band (through 2026)" else ""}")]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard petTax 2025 9000000 200000 [200000] 0 false false == 1492
#guard petTax 2025 8000000 200000 [200000] 0 false false == 0
#guard petTax 2026 10000000 350000 [350000] 0 false true == 0
#guard petTax 2026 10000000 350000 [350000] 0 false false == 2611


/-! ## Oregon statewide transit tax (State of Oregon), employee wages

ORS 320.550 (HB 2017 (2017)), as stated by the Oregon Department of Revenue,
https://www.oregon.gov/dor/programs/businesses/Pages/Statewide-Transit-Tax.aspx (read 30 Nov 2026): "employers began
withholding the tax (one-tenth of 1 percent or .001) from: Wages of Oregon residents (regardless of where the work is
performed). Wages of nonresidents who perform services in Oregon"; "Measure 120 did not pass in the May 19, 2026 primary
election. Please continue to withhold at the rate of one-tenth of 1 percent or .001" (so 0.1 % in 2025 and 2026);
"calculated based on the employee's wages as defined in ORS 316.162"; "Employees who are not subject to regular income tax
withholding ... are subject"; "Self-employment income is not subject to this tax". The liability is the employee's whether
or not the employer withholds. Conditions: Oregon resident (modelled, `resident`, default true) or nonresident working in
Oregon (`workState` = "OR" or `orWages`); wages only (modelled); ORS 316.162 exclusions from wages (not modelled: input wages
are taken as ORS 316.162 wages). Penalties for failing to withhold are not part of the annual liability (not modelled). -/
def orTransitCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if g.entity == .company || !yearOk g || TaxKernel.K.«usState».str h != "OR" then [] else
  let res := TaxKernel.K.«orResident».bool h (TaxKernel.K.«resident».bool h true)
  let w0 := isum (g.household.adults.map (·.wages))
  let w := if w0 > 0 then w0 else pos (TaxKernel.K.«wages».int h)
  let base := if res then w
    else if TaxKernel.K.«orWages».hasEntry h then pos (TaxKernel.K.«orWages».int h)
    else if TaxKernel.K.«workState».str h == "OR" then w else 0
  let tax := divR .halfUp base 1000
  if tax == 0 then [] else
  [flatCharge .pit "Oregon statewide transit tax" tax (level := .state) (bearer := .entity) (base := base)
    (statute := s!"ORS 320.550 (0.1 % of wages as defined in ORS 316.162; {if res then "resident, wages wherever earned" else "nonresident, wages for services in Oregon"}); State of Oregon; {g.year}")]

/-- TriMet (Tri-County Metropolitan Transportation District of Oregon) employer payroll tax and self-employment tax
(usbaws1, 30 Nov 2026). Sub-national level: transit district, Portland tri-county area, Oregon. Source: TriMet Code
Ch. 13 and Ch. 14, PDFs read on https://trimet.org/pdfs/code/TriMet_Code_Chapter_13.pdf (sha256 07a22085b3abe3c4...)
and .../TriMet_Code_Chapter_14.pdf (sha256 36d7e86c8c2adb6e..., version 2/21/25), 30 Nov 2026.
TMC 13.06: "A tax is hereby imposed on every employer of individuals who perform services within the district."
TMC 13.09(A),(B): "an amount equal to the product of (i) the Payroll Tax Rate ... and (ii) the amount of wages paid by
such employer with respect to services performed within the District"; "Calendar Quarters beginning on or after
January 1, 2025 | 0.008237" (2025 and 2026).
TMC 14.10(A)(1),(2): "a tax is imposed annually on every natural person in an amount equal to the product of (i) the
Self-Employment Tax Rate ... and (ii) the amount of such person's Net Earnings from Self-Employment during the Taxable
Year in excess of $400 from activities within the District"; "2025 and subsequent years | 0.008237".
TMC 14.05(C): net earnings from self-employment as in IRC § 1402 (so 92.35 % of net profit, IRC § 1402(a)(12)).
Conditions: services / activities within the District (modelled: `district` = "TriMet", `trimetDistrict`, or a ZIP
code wholly inside the District as listed on trimet.org/taxinfo; partial ZIP codes are not taken); wages paid
(company `payroll`, or `trimetPayroll` for the part for services in the District); TMC 13.03(E) exclusions
(federal and 501(c)(3) employers: input flag `exemptEmployer`; other exclusions not modelled); NESE per person
(`netSelfEmploymentEarnings` if given, else 92.35 % of the adult's `selfEmployment`); the $400 exclusion per person
(modelled); apportionment within/without the District (TMC 14.10(B): `trimetSeShare` percent, default 100). -/
def trimetZips : List String := ["97003","97005","97068","97210","97219","97006","97077","97211","97220","97232",
  "97008","97201","97212","97221","97233","97024","97202","97213","97222","97236","97027","97203","97214","97223",
  "97239","97030","97204","97215","97225","97256","97034","97205","97216","97227","97258","97035","97206","97217",
  "97229","97266","97036","97209","97218","97230","97267"]

def inTriMet (j : Json) : Bool :=
  TaxKernel.K.«usState».str j == "OR" && (TaxKernel.K.«district».str j == "TriMet" || TaxKernel.K.«trimetDistrict».bool j
    || trimetZips.contains (TaxKernel.K.«zip».str j) || trimetZips.contains (TaxKernel.K.«zipCode».str j))

def trimetRate : Int := 8237   -- per 1,000,000 (0.008237), 2025 and 2026

def trimetSe (nese : Int) : Int := divR .halfUp (pos (nese - 400) * trimetRate) 1000000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard trimetSe 120000 == 985
#guard trimetSe 400 == 0

def trimetCharges (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  if g.entity == .company then
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if !inTriMet c || TaxKernel.K.«exemptEmployer».bool c then [] else
    let w := pos (TaxKernel.K.«trimetPayroll».int c (TaxKernel.K.«payroll».int c))
    let tax := divR .halfUp (w * trimetRate) 1000000
    if tax == 0 then [] else
    [flatCharge .payroll "TriMet employer payroll tax" tax (level := .local) (bearer := .entity) (base := w)
      (statute := s!"TriMet Code 13.06, 13.09 (0.008237 of wages for services within the District); Tri-County Metropolitan Transportation District, Oregon; {g.year}")]
  else
    let h := hr g
    if !inTriMet h then [] else
    let share := TaxKernel.K.«trimetSeShare».int h 100
    let adults := g.household.adults
    let neses : List Int := if TaxKernel.K.«netSelfEmploymentEarnings».hasEntry h && adults.length <= 1 then [pos (TaxKernel.K.«netSelfEmploymentEarnings».int h)]
      else adults.map (fun a => divR .down (pos a.selfEmployment * 9235) 10000)
    let tax := isum (neses.map (fun n => trimetSe (divR .down (n * share) 100)))
    if tax == 0 then [] else
    [flatCharge .payroll "TriMet self-employment tax" tax (level := .local) (bearer := .entity) (base := isum neses)
      (statute := s!"TriMet Code 14.05(C), 14.10(A) (0.008237 of net earnings from self-employment over $400 from activities within the District); Tri-County Metropolitan Transportation District, Oregon; {g.year}")]

/-- NYC hotel room occupancy tax, per-room daily amount, and New York State hotel unit fee (usbaws1, 30 Nov 2026).
Read on https://www.nyc.gov/site/finance/business/business-hotel-room-occupancy-tax.page (30 Nov 2026), which sets
out N.Y.C. Admin. Code § 11-2502 (a): "$10 or more, but less than $20 | 50 cents per day per room + the hotel room
occupancy tax rate"; "$20 or more, but less than $30 | $1.00 per day per room"; "$30 or more, but less than $40 |
$1.50 per day per room"; "$40 or more | $2.00 per day per room"; and N.Y. Tax Law § 1104: "New York State Hotel Unit
Fee ($1.50 per unit per day)". Years: 2025 and 2026 (no change published). The percentage part (5.875 %) and the
sales taxes stay in `hotelCharges` (States.lean). Conditions: hotel in New York City (`hotelCity` = "NYC", modelled);
`nights` (input, required; without it no per-day amount is computed), `rooms` (default 1), `units` (default 1);
rent per room per day = `amount` / (nights x rooms) (modelled); permanent resident (180 consecutive days) exempt
(modelled: `permanentResident` or nights >= 180); exempt occupants (governments, UN, § 501(c)(3)-type bodies) via
`exemptOccupant` (input flag). Amounts are in cents and rounded half up to whole dollars. -/
def jarr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

def nycRoomDayCents (rentPerDay : Int) : Int :=
  if rentPerDay >= 40 then 200 else if rentPerDay >= 30 then 150 else if rentPerDay >= 20 then 100
  else if rentPerDay >= 10 then 50 else 0

def nycHotelFeeCharges (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  (jarr (g.raw.getObjValD TaxKernel.K.«consumption».name)).zipIdx.foldr (fun (s, i) acc =>
    if TaxKernel.K.«hotelCity».str s != "NYC" || !TaxKernel.K.«nights».hasEntry s then acc else
    let n := pos (TaxKernel.K.«nights».int s)
    let rooms := max 1 (TaxKernel.K.«rooms».int s 1)
    let units := max 1 (TaxKernel.K.«units».int s 1)
    if n == 0 || n >= 180 || TaxKernel.K.«permanentResident».bool s || TaxKernel.K.«exemptOccupant».bool s then acc else
    let rpd := pos (TaxKernel.K.«amount».int s) / (n * rooms)
    let city := divR .halfUp (nycRoomDayCents rpd * rooms * n) 100
    let unit := divR .halfUp (150 * units * n) 100
    let ev := s!"consumption {i + 1}"
    (if city > 0 then [flatCharge .salesTax "Hotel room occupancy tax, per-room daily amount (New York City)" city (level := .local)
        (event := ev) (base := rooms * n) (statute := s!"N.Y.C. Admin. Code § 11-2502 (a) (rent ${rpd} per room per day: {nycRoomDayCents rpd} cents per room per day); City of New York; {g.year}")] else [])
    ++ [flatCharge .salesTax "Hotel unit fee (New York State, in New York City)" unit (level := .state) (event := ev) (base := units * n)
        (statute := s!"N.Y. Tax Law § 1104 ($1.50 per unit per day); State of New York, collected in New York City; {g.year}")]
    ++ acc) []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nycRoomDayCents 100 == 200
#guard nycRoomDayCents 25 == 100

/-! ## Kentucky school district taxes (usbaws1, 30 Nov 2026)
Official text read (apps.legislature.ky.gov, fetched 2026-11-30):
- KRS 160.605 (statute.aspx?id=3778, sha256 81b4f6095e4c51d3..., effective July 15, 1998): "There is hereby authorized
  the levy of an occupational license tax for schools on salaries, wages, commissions, and other compensation of
  individuals for work done and services performed or rendered in a county and on the net profits of all businesses,
  professions, or occupations from activities conducted in a county." Exempt: Kentucky National Guard training pay,
  election precinct workers' pay (input `kySchoolOltExemptPay`).
- KRS 160.607 (id=56954, sha256 98bf17c0835b1271..., as amended 2026 Ky. Acts ch. 161 § 77, effective April 14,
  2026): (1) "a single uniform rate not to exceed one-half of one percent (0.5%)"; (2) a county of 500,000 or more
  inhabitants may exceed it "by one-quarter of one percent (0.25%)"; (3) from January 1, 2027 no new tax and no rate
  increase. Same cap in 2025 and 2026.
- KRS 160.611 (id=3783, sha256 f167c461c614162d...): "No occupational license tax for schools shall be collected from
  any individual who is not a resident of the school district imposing the school tax."
- KRS 160.621 (2025 text: an archived copy of id=3799, sha256 9a0dbf1869ad3f99...): "an excise
  tax for schools not to exceed twenty percent (20%) on a county resident's state individual income tax liability as
  computed under KRS Chapter 141"; resident = domiciled in the county on December 31. Repealed by 2026 Ky. Acts
  ch. 161 § 133, effective April 14, 2026 (id=56977, sha256 20515d36bcf1e81d...): not applied for 2026.
Conditions: district levy and rate (district resolution; input `kySchoolOltRateBp`, `kySchoolSurtaxPct`) - input;
cap 0.5 % / 0.75 % - modelled (`kyCounty500k`, default true for Jefferson County) ; residence in the district - input
(`schoolDistrictResident`, default `resident`, default true); work in the county - input `kySchoolOltBase`
(default wages plus self-employment net profit); state liability under KRS ch. 141 - input `kyIncomeTaxLiability`
(the 2025 Kentucky tax is not computed by the model). Not modelled: the other 160.605 exempt payers (banks,
insurers, public service companies; these are businesses, not households).
-/

def kySchoolCapBp (big : Bool) : Int := if big then 75 else 50

def kySchoolCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if !yearOk g || TaxKernel.K.«usState».str h != "KY" then [] else
  if !TaxKernel.K.«schoolDistrictResident».bool h (TaxKernel.K.«resident».bool h true) then [] else
  let big := TaxKernel.K.«kyCounty500k».bool h (TaxKernel.K.«county».str h == "Jefferson")
  let olt : List Charge :=
    if !TaxKernel.K.«kySchoolOltRateBp».hasEntry h then [] else
    let bp := min (kySchoolCapBp big) (pos (TaxKernel.K.«kySchoolOltRateBp».int h))
    let dflt := isum (g.household.adults.map (fun a => pos a.wages + pos a.selfEmployment))
    let base := pos ((if TaxKernel.K.«kySchoolOltBase».hasEntry h then pos (TaxKernel.K.«kySchoolOltBase».int h) else dflt) - pos (TaxKernel.K.«kySchoolOltExemptPay».int h))
    if bp == 0 then [] else
    [charge .pit "Kentucky school occupational license tax" base id (fun x => divR .halfUp (x * bp) 10000) (level := .local)
      (statute := s!"KRS 160.605 (compensation for work in the county and net profits {base}), 160.607 (1)-(2) rate {bp} bp (cap {kySchoolCapBp big} bp; district rate input), 160.611 residents only; {g.year}")]
  let sur : List Charge :=
    if g.year != 2025 || !TaxKernel.K.«kySchoolSurtaxPct».hasEntry h || !TaxKernel.K.«kyIncomeTaxLiability».hasEntry h then [] else
    let pct := min 20 (pos (TaxKernel.K.«kySchoolSurtaxPct».int h))
    let base := pos (TaxKernel.K.«kyIncomeTaxLiability».int h)
    if pct == 0 then [] else
    [charge .pit "Kentucky school district income surtax" base id (fun x => divR .halfUp (x * pct) 100) (level := .local)
      (statute := s!"KRS 160.621 (2025; repealed 2026 Ky. Acts ch. 161 § 133 eff. April 14, 2026): {pct} % (cap 20 %) of the KRS ch. 141 liability {base}; county domicile on December 31; {g.year}")]
  olt ++ sur

def hotelFeeF : Family :=
  { name := "5100 New York City hotel per-room and unit fees", covers := [],
    run := fun _ g _ => nycHotelFeeCharges g }

def family : Family :=
  { name := "1300 US local income taxes (New York City, Yonkers, Multnomah County, Metro)",
    covers := [.pit, .payroll],
    run := fun _ g _ => nycCharges g ++ yonkersCharges g ++ multPfaCharges g ++ metroShsCharges g ++ seattlePetCharges g ++ orTransitCharges g ++ trimetCharges g ++ kySchoolCharges g }


/-! ## Georgia local option sales and use taxes (O.C.G.A. § 48-8-80 et seq.; uso9, 4 Dec 2026)
Official texts read (Georgia Department of Revenue, dor.georgia.gov/sales-tax-rates-general, fetched 2026-12-04):
- General Rate Chart effective January 1, 2026 – March 31, 2026 (Q1 2026, sha256 4d46353ed0d1b4dc...):
  "Code 000 - The state sales and use tax rate is 4%. Other than 803 Fulton (Cent. Yards), state tax is included in the jurisdiction rates below."
- General Rate Chart effective April 1, 2026 – June 30, 2026 (Q2 2026, sha256 7fa9d8454db32f4a...).
- General Rate Chart effective July 1, 2026 – September 30, 2026 (Q3 2026, sha256 9ace07040e296e8d...).
- General Rate Chart effective October 1, 2026 – December 31, 2026 (Q4 2026, sha256 c3f2d09531c3e458...).
Covers all 159 Georgia counties plus municipal sub-jurisdictions (Atlanta in Fulton/DeKalb 4.9% local = 8.9% combined;
Hapeville, College Park, East Point in Fulton 4.75% local = 8.75% combined; College Park in Clayton 5.0% local = 9.0%
combined) for Q1–Q4 2026. Guarded strictly to tax year 2026.
Conditions:
- Ordinary taxable retail purchase: modelled via household `usState` = "GA" + `purchaseAmount` or `purchases[]` with
  `salesTaxState` = "GA", `county`/`city`, optional `quarter` (1..4, default 1), optional `localRateBp` override.
- Special food/motor-fuel/enterprise-zone exclusions: not modelled unless `exemption` is set on `purchases[]`.
-/
def gaTrim (s : String) : String :=
  let cs := s.toList.dropWhile (· == ' ')
  String.ofList (cs.reverse.dropWhile (· == ' ')).reverse

def gaNormPlace (s : String) : String :=
  let t := gaTrim s.toLower
  let t := if t.endsWith " county" then gaTrim (String.ofList (t.toList.take (t.toList.length - 7))) else t
  let t := if t.endsWith " city" then gaTrim (String.ofList (t.toList.take (t.toList.length - 5))) else t
  t

/-- All 159 Georgia counties: (lowercase county name, Q1, Q2, Q3, Q4 2026 local rate in bp = combined - 400). -/
def gaCountyLocalBp26 : List (String × Int × Int × Int × Int) := [
  ("appling", 400, 400, 400, 400), ("atkinson", 400, 400, 400, 400), ("bacon", 400, 400, 400, 400), ("baker", 400, 400, 400, 400),
  ("baldwin", 400, 400, 400, 400), ("banks", 500, 500, 500, 500), ("barrow", 400, 400, 400, 400), ("bartow", 300, 300, 300, 300),
  ("ben hill", 400, 400, 400, 400), ("berrien", 500, 500, 500, 500), ("bibb", 300, 400, 400, 400), ("bleckley", 400, 400, 400, 400),
  ("brantley", 400, 400, 400, 400), ("brooks", 400, 400, 400, 400), ("bryan", 500, 500, 500, 500), ("bulloch", 500, 500, 500, 500),
  ("burke", 300, 300, 300, 300), ("butts", 400, 400, 400, 400), ("calhoun", 400, 400, 400, 400), ("camden", 300, 300, 300, 300),
  ("candler", 500, 500, 500, 500), ("carroll", 300, 300, 300, 300), ("catoosa", 300, 300, 300, 300), ("charlton", 300, 300, 300, 400),
  ("chatham", 300, 300, 300, 300), ("chattahoochee", 500, 500, 500, 500), ("chattooga", 400, 500, 500, 500), ("cherokee", 200, 300, 300, 300),
  ("clarke", 400, 400, 400, 400), ("clay", 500, 500, 500, 500), ("clayton", 400, 400, 400, 400), ("clinch", 300, 400, 400, 400),
  ("cobb", 200, 200, 200, 200), ("coffee", 400, 400, 400, 400), ("colquitt", 500, 500, 500, 500), ("columbia", 400, 400, 400, 400),
  ("cook", 500, 500, 500, 500), ("coweta", 400, 400, 400, 400), ("crawford", 300, 400, 400, 400), ("crisp", 400, 400, 400, 400),
  ("dade", 300, 300, 300, 300), ("dawson", 400, 400, 400, 400), ("decatur", 500, 500, 500, 500), ("dekalb", 400, 400, 400, 400),
  ("dodge", 400, 400, 400, 400), ("dooly", 400, 400, 400, 400), ("dougherty", 400, 400, 400, 500), ("douglas", 300, 300, 300, 300),
  ("early", 400, 400, 400, 400), ("echols", 400, 400, 400, 400), ("effingham", 400, 400, 400, 400), ("elbert", 500, 500, 500, 500),
  ("emanuel", 500, 500, 500, 500), ("evans", 500, 500, 500, 500), ("fannin", 300, 300, 300, 300), ("fayette", 300, 300, 300, 300),
  ("floyd", 300, 300, 300, 300), ("forsyth", 300, 300, 300, 300), ("franklin", 300, 300, 300, 300), ("fulton", 375, 375, 375, 375),
  ("gilmer", 300, 300, 300, 300), ("glascock", 400, 400, 400, 400), ("glynn", 300, 300, 300, 300), ("gordon", 400, 400, 400, 400),
  ("grady", 400, 400, 400, 400), ("greene", 400, 400, 400, 400), ("gwinnett", 200, 200, 200, 200), ("habersham", 300, 300, 300, 300),
  ("hall", 300, 300, 300, 300), ("hancock", 400, 400, 400, 400), ("haralson", 400, 400, 400, 400), ("harris", 400, 400, 400, 400),
  ("hart", 300, 300, 300, 300), ("heard", 300, 300, 300, 400), ("henry", 400, 400, 400, 400), ("houston", 300, 300, 300, 400),
  ("irwin", 400, 400, 400, 400), ("jackson", 300, 400, 400, 400), ("jasper", 400, 400, 400, 400), ("jeff davis", 400, 400, 400, 400),
  ("jefferson", 500, 500, 500, 500), ("jenkins", 400, 400, 400, 500), ("johnson", 400, 400, 400, 400), ("jones", 300, 300, 300, 300),
  ("lamar", 500, 500, 500, 500), ("lanier", 400, 400, 400, 400), ("laurens", 400, 400, 400, 400), ("lee", 400, 400, 400, 400),
  ("liberty", 400, 500, 500, 500), ("lincoln", 500, 500, 500, 500), ("long", 500, 500, 500, 500), ("lowndes", 400, 400, 400, 400),
  ("lumpkin", 400, 400, 400, 400), ("macon", 400, 400, 400, 400), ("madison", 400, 400, 300, 300), ("marion", 400, 400, 400, 400),
  ("mcduffie", 500, 500, 500, 500), ("mcintosh", 300, 400, 400, 400), ("meriwether", 400, 400, 400, 400), ("miller", 500, 500, 500, 500),
  ("mitchell", 400, 400, 400, 400), ("monroe", 300, 400, 400, 500), ("montgomery", 400, 400, 400, 400), ("morgan", 400, 400, 400, 400),
  ("murray", 500, 500, 500, 500), ("muscogee", 500, 500, 500, 500), ("newton", 300, 300, 300, 300), ("oconee", 400, 400, 400, 400),
  ("oglethorpe", 500, 500, 500, 500), ("paulding", 300, 300, 300, 300), ("peach", 500, 500, 500, 500), ("pickens", 300, 300, 300, 300),
  ("pierce", 400, 400, 400, 400), ("pike", 300, 300, 300, 300), ("polk", 300, 300, 300, 300), ("pulaski", 400, 400, 400, 400),
  ("putnam", 300, 400, 400, 400), ("quitman", 400, 400, 400, 400), ("rabun", 300, 400, 400, 400), ("randolph", 400, 400, 400, 400),
  ("richmond", 450, 450, 450, 500), ("rockdale", 300, 300, 300, 300), ("schley", 500, 500, 500, 500), ("screven", 400, 400, 400, 400),
  ("seminole", 400, 400, 400, 400), ("spalding", 300, 300, 300, 300), ("stephens", 300, 300, 300, 300), ("stewart", 400, 400, 400, 400),
  ("sumter", 400, 400, 400, 400), ("talbot", 400, 400, 400, 400), ("taliaferro", 400, 400, 400, 400), ("tattnall", 400, 400, 400, 500),
  ("taylor", 400, 400, 400, 400), ("telfair", 400, 400, 400, 400), ("terrell", 400, 400, 400, 400), ("thomas", 400, 400, 400, 400),
  ("tift", 400, 400, 400, 400), ("toombs", 400, 400, 400, 400), ("towns", 400, 400, 400, 300), ("treutlen", 400, 400, 400, 400),
  ("troup", 300, 300, 300, 300), ("turner", 500, 500, 500, 500), ("twiggs", 400, 400, 400, 400), ("union", 300, 300, 300, 300),
  ("upson", 500, 500, 500, 500), ("walker", 400, 400, 400, 400), ("walton", 300, 300, 300, 300), ("ware", 400, 400, 400, 400),
  ("warren", 500, 500, 500, 500), ("washington", 500, 500, 500, 500), ("wayne", 400, 400, 400, 400), ("webster", 400, 400, 400, 400),
  ("wheeler", 400, 400, 400, 400), ("white", 400, 400, 400, 400), ("whitfield", 300, 300, 300, 300), ("wilcox", 400, 400, 400, 500),
  ("wilkes", 500, 500, 500, 500), ("wilkinson", 300, 300, 300, 300), ("worth", 400, 400, 400, 400)
]

-- provenance: statute (expected table parsed from the official source law/ga_dor_rate_chart_2026q1.pdf ... 2026q4.pdf (Georgia DOR Sales and Use Tax Rate Charts, Q1-Q4 2026; sha256 of each in UsGlobal/TableAnchorsGa.lean); parser the build tools)
/-- The local rates of all 159 counties in all four quarters of 2026 are the Department of Revenue's charts. -/
theorem gaCountyLocalBp26_matches_source : gaCountyLocalBp26 = UsTableAnchors.expectedGaCountyLocalBp26 := by
  decide +kernel


def gaPickQ (q : Int) (q1 q2 q3 q4 : Int) : Int :=
  if q == 2 then q2 else if q == 3 then q3 else if q == 4 then q4 else q1

/-- Georgia 2026 local option sales tax rate in basis points (O.C.G.A. § 48-8-80 et seq.; GA DOR Q1–Q4 2026 charts). -/
def gaLocalRateBp26 (county city : String) (quarter : Int) : Int :=
  let c := gaNormPlace county
  let m := gaNormPlace city
  if m == "atlanta" && (c == "" || c == "fulton" || c == "dekalb") then 490
  else if (m == "hapeville" || m == "east point") && (c == "" || c == "fulton") then 475
  else if m == "college park" && c == "fulton" then 475
  else if m == "college park" && c == "clayton" then 500
  else
    match gaCountyLocalBp26.find? (fun (n, _, _, _, _) => n == c) with
    | some (_, q1, q2, q3, q4) => gaPickQ quarter q1 q2 q3 q4
    | none => 0

def gaLocalSalesCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let hhCharges : List Charge :=
    if TaxKernel.K.«usState».str h != "GA" || !TaxKernel.K.«purchaseAmount».hasEntry h then [] else
    let amt := pos (TaxKernel.K.«purchaseAmount».int h)
    if amt <= 0 then [] else
    let county := TaxKernel.K.«county».str h
    let city := TaxKernel.K.«city».str h
    let q := TaxKernel.K.«quarter».int h 1
    let qEff := if q >= 2 && q <= 4 then q else 1
    let locBp := if TaxKernel.K.«localRateBp».hasEntry h then pos (TaxKernel.K.«localRateBp».int h) else gaLocalRateBp26 county city qEff
    let stTax := divR .halfUp (amt * 400) 10000
    let locTax := divR .halfUp (amt * locBp) 10000
    [flatCharge .salesTax "Georgia state sales and use tax" stTax (level := .state) (base := amt)
      (statute := "O.C.G.A. § 48-8-30 (4% state sales and use tax); State of Georgia; 2026")]
    ++ (if locBp > 0 then
      [flatCharge .salesTax "Georgia local option sales and use tax" locTax (level := .local) (base := amt)
        (statute := s!"O.C.G.A. § 48-8-80 et seq. (GA DOR Q{qEff} 2026 general rate chart; {county}/{city} local {locBp} bp); 2026")]
      else [])
  let purchCharges : List Charge :=
    (jarr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.foldr (fun (p, i) acc =>
      if TaxKernel.K.«salesTaxState».str p != "GA" || TaxKernel.K.«localRateBp».int p != 0 then acc else
      if TaxKernel.K.«exemption».str p != "" then acc else
      if !(TaxKernel.K.«county».hasEntry p || TaxKernel.K.«city».hasEntry p) then acc else
      let amt := pos (TaxKernel.K.«price».int p)
      if amt <= 0 then acc else
      let county := TaxKernel.K.«county».str p
      let city := TaxKernel.K.«city».str p
      let q := TaxKernel.K.«quarter».int p 1
      let qEff := if q >= 2 && q <= 4 then q else 1
      let locBp := gaLocalRateBp26 county city qEff
      if locBp <= 0 then acc else
      let locTax := divR .halfUp (amt * locBp) 10000
      flatCharge .salesTax "Georgia local option sales and use tax" locTax (level := .local)
        (event := s!"purchase {i + 1}") (base := amt)
        (statute := s!"O.C.G.A. § 48-8-80 et seq. (GA DOR Q{qEff} 2026 general rate chart; {county}/{city} local {locBp} bp); 2026")
      :: acc) []
  hhCharges ++ purchCharges

def gaLocalSalesF : Family :=
  { name := "5100 Georgia local option sales and use taxes", covers := [],
    run := fun _ g _ => gaLocalSalesCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gaLocalRateBp26 "Fulton" "Atlanta" 1 == 490
#guard gaLocalRateBp26 "DeKalb" "Atlanta" 4 == 490
#guard gaLocalRateBp26 "Fulton" "" 1 == 375
#guard gaLocalRateBp26 "Fulton" "Hapeville" 1 == 475
#guard gaLocalRateBp26 "Clayton" "College Park" 1 == 500
#guard gaLocalRateBp26 "Bibb" "" 1 == 300
#guard gaLocalRateBp26 "Bibb" "" 2 == 400
#guard gaLocalRateBp26 "Richmond" "" 3 == 450
#guard gaLocalRateBp26 "Richmond" "" 4 == 500
#guard gaLocalRateBp26 "Gwinnett" "" 1 == 200


/-- Cook County, IL Code §§ 74-63, 74-64 (Ord. 24-3623, held exchange/law/US/il_cook_board_24_3623_pdf.body,
SHA256 c69badbe; Ord. 26-0936, eff. June 1, 2026, held exchange/law/US/il_cook_board_26_0936_pdf.body,
SHA256 e0cbff39): assessment level percentages by Cook County real property class.
- Class 1 (§§ 74-63(1), 74-64(1)): unimproved real estate, 10%.
- Class 2 (§§ 74-63(2), 74-64(2)): residential <=6 units, farms, condos/co-ops, SROs, B&Bs, 10%.
- Class 3 (§§ 74-63(3), 74-64(3)): multi-family residential >6 units, 10%.
- Class 4 (§§ 74-63(4), 74-64(4)): non-residential not-for-profit, 20%.
- Class 5a / 5b (§§ 74-63(5)-(6), 74-64(5)-(6)): commercial / industrial, 25%.
- Class 6b (§§ 74-63(7), 74-64(7)): industrial incentive, 10% yrs 1-10 (and 10-yr renewals), 15% yr 11, 20% yr 12, 25% after.
- Class C (§§ 74-63(8), 74-64(8)): remediated property incentive, 10% yrs 1-10, 15% yr 11, 20% yr 12, 25% after.
- Class 7c (§§ 74-63(11), 74-64(11), Ord. 26-0936): 5-yr renewable commercial urban relief, 10% yrs 1-3, 15% yr 4, 20% yr 5, 25% after.
- Class 7a & 7b (§ 74-64(9)-(10), held Ord. 24-3623): "Ten percent for first ten years, 15 percent in year 11 and 20 percent in year 12", 25% after.
- Class 7d (§§ 74-63(12), 74-64(12), Ord. 26-0936): food-desert grocery store, 10% yrs 1-10 (one 12-yr renewal), 15% yr 11, 20% yr 12, 25% after.
- Class 8 (§ 74-64(13), held Ord. 24-3623): "Ten percent for first ten years and for any subsequent ten-year renewal periods; if the incentive is not renewed, 15 percent in year 11 and 20 percent in year 12", 25% after.
- Class 8 MICRO (§ 74-64(14), held Ord. 24-3623): "Ten percent for 30 years with no renewal periods", 25% after.
- Class 9 (§ 74-64(15), held Ord. 24-3623): "Ten percent for an initial ten-year period, renewable upon application for additional ten-year periods."
- Class S (§ 74-64(16), held Ord. 24-3623): "Ten percent for the term of the Section 8 contract renewal under the mark up to market option, as defined herein, and for any additional terms of renewal".
- Class L (§ 74-63(17), Ord. 24-3623): landmark commercial/industrial rehab >=50% market value, 10% yrs 1-10, 15% yr 11, 20% yr 12, 25% after.
- Class 10 (§ 74-63(18), Ord. 24-3623): non-owner-occupied licensed B&B <=6 units, 10%.
Guarded to tax year 2026; uses IDOR final 2025 Cook equalizer 3.0300 (equalizerBp default 30300),
Cook County Clerk 2025 Tax Rate Report City of Chicago composite 6.853% (taxRatePer100k default 6853),
and 35 ILCS 200/15-175 $10,000 EAV general homestead exemption for Class 2 when homestead=true. -/
def cookClassPct (cls : String) (mv incYr rehab units : Int) (hasRehab hasUnits ownerOcc : Bool) : Int :=
  let c := cls.toLower
  let y := if incYr > 0 then incYr else 1
  let yr12 := if y ≤ 10 then 10 else if y == 11 then 15 else if y == 12 then 20 else 25
  if c == "1" || c == "2" || c == "3" then 10
  else if c == "4" then 20
  else if c == "5a" || c == "5b" then 25
  else if c == "6b" || c == "c" || c == "7a" || c == "7b" || c == "7d" || c == "8" then yr12
  else if c == "8_micro" || c == "8 micro" || c == "8micro" then
    if y ≤ 30 then 10 else 25
  else if c == "9" || c == "s" then 10
  else if c == "7c" then
    if y ≤ 3 then 10 else if y == 4 then 15 else if y == 5 then 20 else 25
  else if c == "l" then
    if (!hasRehab || rehab * 2 ≥ mv) then yr12 else 25
  else if c == "10" then
    if (!ownerOcc && (!hasUnits || units ≤ 6)) then 10 else 25
  else 0

def cookCountyPropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "IL" || (TaxKernel.K.«county».str h).toLower != "cook" then [] else
  if !TaxKernel.K.«propertyClass».hasEntry h || !TaxKernel.K.«marketValue».hasEntry h then [] else
  let cls := TaxKernel.K.«propertyClass».str h
  let mv := pos (TaxKernel.K.«marketValue».int h)
  let incYr := TaxKernel.K.«incentiveYear».int h 1
  let hasRehab := TaxKernel.K.«rehabInvestment».hasEntry h
  let rehab := pos (TaxKernel.K.«rehabInvestment».int h)
  let hasUnits := TaxKernel.K.«units».hasEntry h
  let units := pos (TaxKernel.K.«units».int h)
  let ownerOcc := TaxKernel.K.«ownerOccupied».bool h
  let pct := cookClassPct cls mv incYr rehab units hasRehab hasUnits ownerOcc
  if pct ≤ 0 || mv ≤ 0 then [] else
  let av := divR .halfUp (mv * pct) 100
  let eqBp := if TaxKernel.K.«equalizerBp».hasEntry h then pos (TaxKernel.K.«equalizerBp».int h) else 30300
  let eav := divR .halfUp (av * eqBp) 10000
  let ex := if TaxKernel.K.«homestead».bool h && cls.toLower == "2" then 10000 else 0
  let taxable := pos (eav - ex)
  let ratePer100k := if TaxKernel.K.«taxRatePer100k».hasEntry h then pos (TaxKernel.K.«taxRatePer100k».int h) else 6853
  let due := divR .halfUp (taxable * ratePer100k) 100000
  [flatCharge .propertyRecurrent s!"Cook County real property tax (class {cls})" due (level := .local) (base := taxable)
    (statute := s!"Cook County, IL Code §§ 74-63, 74-64 (Ord. 24-3623, Ord. 26-0936; class {cls} at {pct}% of market value {mv}, equalizer {eqBp}/10000, rate {ratePer100k}/100000); 35 ILCS 200/15-175; 2026")]

def cookCountyPropertyF : Family :=
  { name := "4105 Cook County real property tax classification (Cook County Code §§ 74-63, 74-64)",
    covers := [],
    run := fun _ g _ => cookCountyPropertyCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cookClassPct "1" 200000 1 0 0 false false false == 10
#guard cookClassPct "4" 1000000 1 0 0 false false false == 20
#guard cookClassPct "5a" 1800000 1 0 0 false false false == 25
#guard cookClassPct "6b" 3000000 11 0 0 false false false == 15
#guard cookClassPct "7c" 1500000 4 0 0 false false false == 15
#guard cookClassPct "7d" 1400000 12 0 0 false false false == 20
#guard cookClassPct "L" 2000000 1 1200000 0 true false false == 10
#guard cookClassPct "L" 2000000 1 800000 0 true false false == 25
#guard cookClassPct "10" 650000 1 0 5 false true false == 10
#guard cookClassPct "10" 650000 1 0 7 false true false == 25
#guard cookClassPct "7a" 2000000 5 0 0 false false false == 10
#guard cookClassPct "7b" 2000000 11 0 0 false false false == 15
#guard cookClassPct "8" 3000000 3 0 0 false false false == 10
#guard cookClassPct "8_MICRO" 5000000 15 0 0 false false false == 10
#guard cookClassPct "8_MICRO" 5000000 31 0 0 false false false == 25
#guard cookClassPct "9" 4000000 1 0 0 false false false == 10
#guard cookClassPct "S" 3500000 1 0 0 false false false == 10


/-! ## Michigan city income taxes (Uniform City Income Tax Ordinance, MCL §§ 141.501–141.787)
Sub-national level: municipal (24 Michigan cities levying a city income tax).
Official text read (fetched 2026-12-04T18:19Z):
- City of Grand Rapids, "Other Michigan Cities with Income Tax",
  https://www.grandrapidsmi.gov/departments/fiscal-services/income-tax/other-michigan-cities-with-income-tax/
  (sha256 411ae8fce28f24644a2cb0ae85dc058e561b159a84c00acb9a7c9313de694b5c): lists all 24 cities with
  exemption amount, part-year proration flag (Yes only for Ionia and Muskegon), resident rate, and nonresident rate:
  Detroit 2.40% / 1.20% ($600); Highland Park 2.00% / 1.00% ($600); Grand Rapids 1.50% / 0.75% ($600);
  21 cities at 1.00% / 0.50% with exemptions $600 (Albion, Big Rapids, East Lansing, Flint, Hamtramck,
  Jackson, Lansing, Lapeer, Muskegon [prorated], Muskegon Heights, Pontiac, Port Huron, Walker),
  $700 (Ionia [prorated]), $750 (Battle Creek, Benton Harbor, Springfield), $1,000 (Hudson, Portland, Saginaw),
  $3,000 (Grayling).
- City of Grand Rapids, "Income Tax Guide for Individuals",
  https://www.grandrapidsmi.gov/departments/fiscal-services/income-tax/individual-taxpayers/income-tax-guide-for-individuals/
  (sha256 914cd6cfaa2694ac16e3f20e7eb5b2abc81dd76bed68c6474218d60dedfad166):
  "July 1, 2010 - Present Individual Tax Rate: Residents 1.5%, Nonresidents 0.75%";
  "If you are a single person or married filing separately and your income is greater than $600, you must file a return.
  If you are married, filing jointly with your spouse and your income is greater than $1,200, you must file a return.
  If you are a single person and are age 65 or older and your income is greater than $1,200, you must file a return.
  If you are married filing jointly with your spouse and both you and your spouse are age 65 or older and your income is
  greater than $2,400, you must file a return."
  Residents taxed on wages, business profits, interest, dividends, capital gains, rental income; Social Security,
  unemployment, U.S./state/local bond interest, military pay, and 1099-R qualified pensions are nontaxable.
  Nonresidents taxed on compensation for services performed in the city and city-sourced business/rental profits
  (interest, dividends, royalties nontaxable).
In force for tax years 2025 and 2026 (guarded by `yearOk`).
Conditions: Michigan city (`usState` = "MI", `city` matches one of the 24 cities) - modelled;
resident vs nonresident (`cityResident`, default `resident`, default true) - modelled;
personal exemptions + age 65+ / blind extra exemptions + dependents - modelled;
part-year exemption proration (`partYearMonths`, applied only for Ionia and Muskegon) - modelled;
nonresident city-sourced income (`miCitySourceIncome` / `citySourceIncome`, default earned income) - modelled;
employee expenses and IRA deduction (`employeeExpenses`, `iraDeduction`) - input;
not modelled: corporate/trust city returns, Renaissance Zone deduction, credit for tax paid to another city.
-/

/-- (canonical lowercase key, display name, exemption USD, prorate part-year, resident bp, nonresident bp) -/
def miCityTable : List (String × String × Int × Bool × Int × Int) := [
  ("albion", "Albion", 600, false, 100, 50),
  ("battle creek", "Battle Creek", 750, false, 100, 50),
  ("benton harbor", "Benton Harbor", 750, false, 100, 50),
  ("big rapids", "Big Rapids", 600, false, 100, 50),
  ("detroit", "Detroit", 600, false, 240, 120),
  ("east lansing", "East Lansing", 600, false, 100, 50),
  ("flint", "Flint", 600, false, 100, 50),
  ("grand rapids", "Grand Rapids", 600, false, 150, 75),
  ("grayling", "Grayling", 3000, false, 100, 50),
  ("hamtramck", "Hamtramck", 600, false, 100, 50),
  ("highland park", "Highland Park", 600, false, 200, 100),
  ("hudson", "Hudson", 1000, false, 100, 50),
  ("ionia", "Ionia", 700, true, 100, 50),
  ("jackson", "Jackson", 600, false, 100, 50),
  ("lansing", "Lansing", 600, false, 100, 50),
  ("lapeer", "Lapeer", 600, false, 100, 50),
  ("muskegon", "Muskegon", 600, true, 100, 50),
  ("muskegon heights", "Muskegon Heights", 600, false, 100, 50),
  ("pontiac", "Pontiac", 600, false, 100, 50),
  ("port huron", "Port Huron", 600, false, 100, 50),
  ("portland", "Portland", 1000, false, 100, 50),
  ("saginaw", "Saginaw", 1000, false, 100, 50),
  ("springfield", "Springfield", 750, false, 100, 50),
  ("walker", "Walker", 600, false, 100, 50)
]

def miNormCity (s : String) : String :=
  let t := s.trimAscii.toString.toLower
  let t := if t.startsWith "city of " then (t.drop 8).toString.trimAscii.toString else t
  if t == "pontaic" then "pontiac" else t

def miCityLookup (city : String) : Option (String × Int × Bool × Int × Int) :=
  let k := miNormCity city
  match miCityTable.find? (fun (key, _, _, _, _, _) => key == k) with
  | some (_, disp, ex, pro, resBp, nonresBp) => some (disp, ex, pro, resBp, nonresBp)
  | none => none

def miCityTaxCalc (income exAmt nEx rateBp : Int) (prorate : Bool) (months : Int) : Int :=
  let effMonths := if prorate && months > 0 && months < 12 then months else 12
  let totalEx := divR .halfUp (nEx * exAmt * effMonths) 12
  let ti := pos (income - totalEx)
  divR .halfUp (ti * rateBp) 10000

def miCityIncomeCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || !yearOk g then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "MI" then [] else
  let cityStr := TaxKernel.K.«city».str h
  if cityStr == "" then [] else
  match miCityLookup cityStr with
  | none => []
  | some (disp, exAmt, prorate, resBp, nonresBp) =>
    let res := TaxKernel.K.«cityResident».bool h (TaxKernel.K.«resident».bool h true)
    let rateBp := if res then resBp else nonresBp
    let fs := (TaxKernel.K.«filingStatus».str h).toUpper
    let isMfj := fs == "MFJ" || fs == "MARRIED_JOINT" || (fs == "" && g.household.married)
    let adultEarned := isum (g.household.adults.map (fun a => pos a.wages + pos a.selfEmployment))
    let earned := if adultEarned > 0 then adultEarned else pos (TaxKernel.K.«wages».int h) + pos (TaxKernel.K.«selfEmployment».int h)
    let unearned := pos g.household.interest + pos g.household.dividends + pos g.household.capitalGains + pos g.household.rentalIncome + isum (g.incomes.map (·.amount))
    let grossBase :=
      if TaxKernel.K.«miCityIncome».hasEntry h then pos (TaxKernel.K.«miCityIncome».int h)
      else if res then earned + unearned
      else if TaxKernel.K.«miCitySourceIncome».hasEntry h then pos (TaxKernel.K.«miCitySourceIncome».int h)
      else if TaxKernel.K.«citySourceIncome».hasEntry h then pos (TaxKernel.K.«citySourceIncome».int h)
      else earned
    let ded := pos (TaxKernel.K.«iraDeduction».int h) + pos (TaxKernel.K.«employeeExpenses».int h)
    let netBase := pos (grossBase - ded)
    let baseAdults : Int := if isMfj then 2 else 1
    let adultSeniors : Int := (g.household.adults.take (if isMfj then 2 else 1)).foldl (fun acc a => acc + (if a.age ≥ 65 then 1 else 0)) 0
    let topSenior : Int := if adultSeniors == 0 && TaxKernel.K.«age».int h ≥ 65 then 1 else 0
    let blindEx : Int := (if TaxKernel.K.«blind».bool h then 1 else 0) + (if isMfj && TaxKernel.K.«spouseBlind».bool h then 1 else 0)
    let depEx : Int := if !g.household.children.isEmpty then g.household.children.length else pos (TaxKernel.K.«dependents».int h)
    let nEx : Int := baseAdults + adultSeniors + topSenior + blindEx + depEx
    let months := if TaxKernel.K.«partYearMonths».hasEntry h then pos (TaxKernel.K.«partYearMonths».int h) else 12
    let effMonths := if prorate && months > 0 && months < 12 then months else 12
    let totalEx := divR .halfUp (nEx * exAmt * effMonths) 12
    let ti := pos (netBase - totalEx)
    let due := divR .halfUp (ti * rateBp) 10000
    [flatCharge .pit s!"Michigan city income tax ({disp})" due (level := .local) (base := ti)
      (statute := s!"Mich. Comp. Laws §§ 141.501-141.787 (Uniform City Income Tax Ordinance; City of {disp}, MI, {if res then "resident" else "nonresident"} rate {rateBp} bp, exemption ${exAmt} x {nEx}{if effMonths < 12 then s!" prorated {effMonths}/12" else ""}); {g.year}")]

def miCityIncomeF : Family :=
  { name := "1150 Michigan city income taxes (MCL §§ 141.501-141.787)",
    covers := [],
    run := fun _ g _ => miCityIncomeCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard miCityTaxCalc 60000 600 1 150 false 12 == 891
#guard miCityTaxCalc 60000 600 1 240 false 12 == 1426
#guard miCityTaxCalc 60000 600 1 75 false 12 == 446
#guard miCityTaxCalc 60000 3000 1 100 false 12 == 570
#guard miCityTaxCalc 60000 600 2 200 false 12 == 1176
#guard miCityTaxCalc 60000 700 1 100 true 6 == 597
#guard miCityTaxCalc 600 600 1 150 false 12 == 0

/-- Missouri constitutional charter city earnings tax (Kansas City and St. Louis, tax year 2026;
uso68 / 4 Neon, 2026-12-04).
Sub-national level: municipal (City of Kansas City, MO; City of St. Louis, MO).
Official sources (all fetched 2026-12-04T18:23Z-18:24Z; kcmo.gov returned HTTP 403 and stlouis-mo.gov
refused connection, not retried):
- https://revisor.mo.gov/main/OneSection.aspx?section=92.111 (eff. 02 Nov 2010; sha256 6492aca7be4577ded440afec12bff7598047a4a2788580ac9e84f2b009c97bf9):
  § 92.111.1: "After December 31, 2011, no city, including any constitutional charter city, shall impose or
  levy an earnings tax, except a constitutional charter city that imposed or levied an earnings tax on
  November 2, 2010, may continue to impose the earnings tax if it submits to the voters of such city
  pursuant to section 92.115 the question whether to continue such earnings tax for a period of five years
  and a majority of such qualified voters voting thereon approve such question".
  § 92.111.2: "the term 'earnings tax' means a tax on the: (1) Salaries, wages, commissions and other
  compensation earned by its residents; (2) Salaries, wages, commissions and other compensation earned by
  nonresidents of the city for work done or services performed or rendered in the city; (3) Net profits of
  associations, businesses or other activities conducted by residents; (4) Net profits of associations,
  businesses or other activities conducted in the city by nonresidents; (5) Net profits earned by all
  corporations as the result of work done or services performed or rendered and business or other activities."
- https://revisor.mo.gov/main/OneSection.aspx?section=92.115 (eff. 02 Nov 2010; sha256 7a5af15f6ef6a0550233a28b495de3cbf6a3fdadc0d43e7174418c03b0956423):
  5-year voter continuation ballot requirement.
- https://revisor.mo.gov/main/OneSection.aspx?section=92.120 (eff. 28 Aug 1959; sha256 f161d12784950c9e8d6eed8457903da5c3a8de2338b26812ef95fa072b6c2b6b):
  "The tax on salaries, wages, commissions and other compensation of individuals, subject to tax, and on the
  net profits or earnings of associations, businesses or other activities, and corporations, subject to tax,
  shall not be in excess of one percent per annum."
- https://revisor.mo.gov/main/OneSection.aspx?section=92.130 (eff. 28 Aug 1973; sha256 c343e0cbc32488bdad31d0cbae10d3653fac445854956290c32440316903d66a):
  exempt entities and exempt income (passive investment income is outside the § 92.111.2 base).
- https://revisor.mo.gov/main/OneSection.aspx?section=92.150 (eff. 28 Aug 1953; sha256 25eec2e70ef5df5e935d28f76515bff4c4b7c11cd970100655544f9db063e180):
  "The net profits or earnings of associations, businesses or other activities, and corporations shall be
  ascertained and determined by deducting the necessary expenses of operation from the gross profits or earnings."
- https://dor.mo.gov/faq/taxation/individual/general.html (sha256 13f2ce1b74642dc533f4ccf812538ea8e459fd5e2452d66c4db1f3de4cf0c087):
  "The cities of St. Louis City and Kansas City levy a city earnings tax."

Year in force: 2026 (guarded to `g.year == 2026` so 2025 rows are untouched).
Conditions:
- usState = "MO" and city in {Kansas City, St. Louis} (modelled); other MO cities return no charge (§ 92.111.1).
- Resident vs. nonresident (`cityResident` / `resident` input flag, default resident true when city is given):
  residents taxed on wages/compensation + business/self-employment net profits (§ 92.111.2(1),(3));
  nonresidents taxed on city-sourced earnings (`moCitySourceEarnings`, `citySourceIncome`, or prorated via
  `cityWorkDays`/`totalWorkDays`, else earned compensation/net profits; § 92.111.2(2),(4)).
- Corporations (`entity == .company`): 1% on city-sourced net profits (§ 92.111.2(5), § 92.150).
- Passive/unearned income (interest, dividends, capital gains, retirement): excluded (§ 92.111.2).
- Not modelled: § 92.130.1 exempt-entity status, resident credit for earnings tax paid to another city,
  multi-factor corporate apportionment formula when city-sourced profits are not directly supplied. -/

def moEarningsCity (city : String) : Option String :=
  let t := city.trimAscii.toString.toLower
  let t := if t.startsWith "city of " then (t.drop 8).toString.trimAscii.toString else t
  if t == "kansas city" || t == "kc" || t == "kcmo" then some "Kansas City"
  else if t == "st. louis" || t == "st louis" || t == "saint louis" || t == "st. louis city" || t == "st louis city" then some "St. Louis"
  else none

def moEarningsCalc (base : Int) : Int :=
  divR .halfUp (pos base * 100) 10000

def moEarningsTaxCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  if g.entity == .company then
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if TaxKernel.K.«usState».str c != "MO" then [] else
    match moEarningsCity (TaxKernel.K.«city».str c) with
    | none => []
    | some disp =>
      let base :=
        if TaxKernel.K.«moCityNetProfits».hasEntry c then pos (TaxKernel.K.«moCityNetProfits».int c)
        else if TaxKernel.K.«netProfits».hasEntry c then pos (TaxKernel.K.«netProfits».int c)
        else if TaxKernel.K.«taxableIncome».hasEntry c then pos (TaxKernel.K.«taxableIncome».int c)
        else if TaxKernel.K.«profit».hasEntry c then pos (TaxKernel.K.«profit».int c)
        else pos (TaxKernel.K.«netIncome».int c)
      let due := moEarningsCalc base
      [flatCharge .cit s!"Missouri city earnings tax ({disp})" due (level := .local) (base := base)
        (statute := s!"RSMo §§ 92.111.1-.2, 92.115, 92.120, 92.150 (City of {disp}, MO; 1% municipal earnings tax on corporate net profits); {g.year}")]
  else
    let h := hr g
    if TaxKernel.K.«usState».str h != "MO" then [] else
    match moEarningsCity (TaxKernel.K.«city».str h) with
    | none => []
    | some disp =>
      let res := TaxKernel.K.«cityResident».bool h (TaxKernel.K.«resident».bool h true)
      let adultEarned := isum (g.household.adults.map (fun a => pos a.wages + pos a.selfEmployment))
      let earned :=
        (if adultEarned > 0 then adultEarned else pos (TaxKernel.K.«wages».int h) + pos (TaxKernel.K.«selfEmployment».int h))
        + pos (TaxKernel.K.«businessNetProfits».int h)
      let base :=
        if TaxKernel.K.«moCityEarnings».hasEntry h then pos (TaxKernel.K.«moCityEarnings».int h)
        else if res then earned
        else if TaxKernel.K.«moCitySourceEarnings».hasEntry h then pos (TaxKernel.K.«moCitySourceEarnings».int h)
        else if TaxKernel.K.«citySourceIncome».hasEntry h then pos (TaxKernel.K.«citySourceIncome».int h)
        else if (TaxKernel.K.«cityWorkDays».hasEntry h || TaxKernel.K.«workDaysInCity».hasEntry h) && TaxKernel.K.«totalWorkDays».hasEntry h && TaxKernel.K.«totalWorkDays».int h > 0 then
          -- RSMo §§ 92.111, 92.115, 92.120 nonresident work-day allocation (accepts cityWorkDays or workDaysInCity)
          let wdRaw := if TaxKernel.K.«cityWorkDays».hasEntry h then pos (TaxKernel.K.«cityWorkDays».int h) else pos (TaxKernel.K.«workDaysInCity».int h)
          let wd := min wdRaw (pos (TaxKernel.K.«totalWorkDays».int h))
          divR .halfUp (earned * wd) (pos (TaxKernel.K.«totalWorkDays».int h))
        else earned
      let due := moEarningsCalc base
      [flatCharge .pit s!"Missouri city earnings tax ({disp})" due (level := .local) (base := base)
        (statute := s!"RSMo §§ 92.111.1-.2, 92.115, 92.120, 92.150 (City of {disp}, MO; 1% municipal earnings tax, {if res then "resident wages and net profits" else "nonresident city-sourced wages and net profits"}); {g.year}")]

def moEarningsTaxF : Family :=
  { name := "1151 Missouri city earnings tax (RSMo §§ 92.111, 92.115, 92.120)",
    covers := [],
    run := fun _ g _ => moEarningsTaxCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard moEarningsCalc 80000 == 800
#guard moEarningsCalc 85000 == 850
#guard moEarningsCalc 50000 == 500
#guard moEarningsCalc 250000 == 2500
#guard moEarningsCity "Kansas City" == some "Kansas City"
#guard moEarningsCity "St. Louis" == some "St. Louis"
#guard moEarningsCity "Springfield" == none

/-- Texas local property tax rate effective per $1,000,000 of taxable value ($0.0001 per $100)
  under Tex. Tax Code §§ 26.04, 26.05, 26.08(n) (official text:
  https://statutes.capitol.texas.gov/Docs/TX/htm/TX.26.htm, fetched 2026-12-04,
  sha256 8408bdf6e04418372d15b66b979321238c156e41815619eb9ff703cf8dab9ead):
  - § 26.05(a): each taxing unit adopts an annual rate in two separately approved components:
    (1) debt service (I&S) rate and (2) maintenance and operations (M&O) rate.
  - § 26.05(c): if no rate is timely adopted, the rate is the lower of the no-new-revenue tax rate
    or the preceding tax year's adopted rate.
  - § 26.04(c)(2)(A) (special taxing unit): voter-approval rate = (NNR M&O * 1.08) + current debt rate.
  - § 26.04(c)(2)(B) (other taxing unit): voter-approval rate = (NNR M&O * 1.035) + current debt rate + unused increment rate.
  - § 26.08(n) (school district): voter-approval rate = MCR + max(preceding enrichment, $0.05/$100) + current debt rate.
  Conditions:
  - overlapping county, city, ISD, special district units & rates: input list `txLocalProperty.units`;
  - taxable value per unit (reflecting unit-specific exemptions): input `taxableValue` (unit or top-level);
  - timely adoption fallback (§ 26.05(c)): input flag `timelyAdopted`;
  - voter approval override above voter-approval rate: input flag `voterApproved`;
  - sales tax gain / disaster relief / de minimis adjustments (§§ 26.041, 26.042, 26.063): not modelled. -/
def txUnitEffRatePerM (kind : String) (timelyAdopted voterApproved : Bool)
    (proposedPerM debtPerM nnrPerM priorPerM nnrMoPerM unusedIncPerM mcrPerM priorEnrichPerM : Int)
    (hasVarInput : Bool) : Int :=
  if !timelyAdopted then
    min (pos nnrPerM) (pos priorPerM)
  else if !voterApproved && hasVarInput then
    let varRate :=
      if kind == "special" then
        divR .down (pos nnrMoPerM * 108) 100 + pos debtPerM
      else if kind == "isd" then
        pos mcrPerM + max (pos priorEnrichPerM) 500 + pos debtPerM
      else
        divR .down (pos nnrMoPerM * 1035) 1000 + pos debtPerM + pos unusedIncPerM
    min (pos proposedPerM) varRate
  else
    pos proposedPerM

def txLocalPropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "TX" then [] else
  match h.getObjVal? TaxKernel.K.«txLocalProperty».name with
  | .error _ | .ok .null => []
  | .ok cfg =>
    let defVal := pos (TaxKernel.K.«taxableValue».int cfg)
    let units : List Json := match cfg.getObjValD TaxKernel.K.«units».name with | .arr a => a.toList | _ => []
    units.filterMap fun u =>
      let val := if TaxKernel.K.«taxableValue».hasEntry u then pos (TaxKernel.K.«taxableValue».int u) else defVal
      if val == 0 then none else
      let name := let s := TaxKernel.K.«name».str u; if s == "" then "Taxing unit" else s
      let kind := (TaxKernel.K.«kind».str u).toLower
      let mo := pos (TaxKernel.K.«moRatePerM».int u)
      let debt := pos (TaxKernel.K.«debtRatePerM».int u)
      let proposed := if TaxKernel.K.«adoptedRatePerM».hasEntry u then pos (TaxKernel.K.«adoptedRatePerM».int u) else mo + debt
      let timely := TaxKernel.K.«timelyAdopted».bool u true
      let approved := TaxKernel.K.«voterApproved».bool u false
      let nnr := pos (TaxKernel.K.«nnrRatePerM».int u)
      let prior := pos (TaxKernel.K.«priorYearRatePerM».int u)
      let nnrMo := pos (TaxKernel.K.«nnrMoRatePerM».int u)
      let unusedInc := pos (TaxKernel.K.«unusedIncrementPerM».int u)
      let mcr := pos (TaxKernel.K.«mcrRatePerM».int u)
      let priorEnrich := pos (TaxKernel.K.«priorEnrichmentPerM».int u)
      let curDebt := if TaxKernel.K.«currentDebtRatePerM».hasEntry u then pos (TaxKernel.K.«currentDebtRatePerM».int u) else debt
      let hasVar := if kind == "isd" then TaxKernel.K.«mcrRatePerM».hasEntry u else TaxKernel.K.«nnrMoRatePerM».hasEntry u
      let effRate := txUnitEffRatePerM kind timely approved proposed curDebt nnr prior nnrMo unusedInc mcr priorEnrich hasVar
      let due := divR .halfUp (val * effRate) 1000000
      some (flatCharge .propertyRecurrent s!"Texas local property tax ({name})" due (level := .local) (base := val)
        (statute := s!"Tex. Tax Code §§ 26.04, 26.05{if kind == "isd" then ", 26.08(n)" else ""} ({name}, effective rate {effRate}/1000000 on taxable value ${val}); {g.year}"))

def txLocalPropertyF : Family :=
  { name := "4106 Texas overlapping local property tax rates (Tex. Tax Code §§ 26.04, 26.05)",
    covers := [],
    run := fun _ g _ => txLocalPropertyCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard txUnitEffRatePerM "general" true false 5500 1000 0 0 4000 100 0 0 true == 5240
#guard txUnitEffRatePerM "special" true false 1200 0 0 0 1000 0 0 0 true == 1080
#guard txUnitEffRatePerM "isd" true false 10000 2000 0 0 0 0 6800 400 true == 9300
#guard txUnitEffRatePerM "general" false false 5000 0 4200 4500 0 0 0 0 false == 4200

/-! ## Chicago personal property use taxes (non-titled & titled), 2026 (uso71)
Sub-national level: City of Chicago, Illinois (municipal).
Official sources read (fetched 2026-12-04):
- Chicago Dept. of Finance, Use Tax for Non-Titled Personal Property
  (https://www.chicago.gov/city/en/depts/fin/supp_info/revenue/tax_list/use_tax_for_non-titledpersonalproperty.html,
  published 2025-12-30, sha256 409da9ed107fe28813b39ca054a9b9b91119981043547d47e0696cbebcd4b15c),
  Chicago Mun. Code Ch. 3-27: "The Use Tax for Non-Titled Personal Property imposes a tax on the purchase of
  non-titled tangible personal property for use in Chicago from a retailer located outside Chicago."
  Rate: "1% of taxable purchases (first $2,500.00 of purchases each year are exempt)".
- Chicago Dept. of Finance, Use Tax for Titled Personal Property
  (https://www.chicago.gov/city/en/depts/fin/supp_info/revenue/tax_list/use_tax_for_titledpersonalproperty.html,
  published 2025-12-30, sha256 2a2553e0de6108589b40fa9335b203d1e7f5c3a690e19400d050cc9982cd9163),
  Chicago Mun. Code Ch. 3-28: "The Use Tax for Titled Personal Property imposes a tax on the purchase of
  titled tangible personal property for use in Chicago from a vendor located outside Chicago."
  Rate: "1.25% of taxable purchases".
Conditions: purchase from out-of-Chicago retailer/vendor for use in Chicago (input object `chicagoPersonalPropertyUse`);
annual $2,500 exemption on non-titled purchases (modelled); resale/statutory use exemptions not separately modelled.
Tax year in force: 2026. -/

def optSubObj (g : CanonGlobal) (k : String) : Option Json :=
  let h := hr g
  if hasK h k then some (h.getObjValD k)
  else if hasK g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if hasK c k then some (c.getObjValD k) else none

def chicagoNonTitledUseTax (purchases : Int) : Int :=
  divR .halfUp (pos (pos purchases - 2500) * 100) 10000

def chicagoTitledUseTax (purchases : Int) : Int :=
  divR .halfUp (pos purchases * 125) 10000

def chicagoUseCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match optSubObj g "chicagoPersonalPropertyUse" with
  | none => []
  | some o =>
    let nt := pos (TaxKernel.K.«nonTitledPurchases».int o)
    let ti := pos (TaxKernel.K.«titledPurchases».int o)
    let ntTax := chicagoNonTitledUseTax nt
    let tiTax := chicagoTitledUseTax ti
    let c1 := if TaxKernel.K.«nonTitledPurchases».hasEntry o then
      [flatCharge .salesTax "Chicago non-titled personal property use tax" ntTax (level := .local)
        (base := pos (nt - 2500))
        (statute := s!"Chicago Mun. Code Ch. 3-27 (1% of non-titled tangible personal property purchased outside Chicago for use in Chicago exceeding $2,500 annual exemption; purchases {nt}); City of Chicago, IL; 2026")]
      else []
    let c2 := if TaxKernel.K.«titledPurchases».hasEntry o then
      [flatCharge .salesTax "Chicago titled personal property use tax" tiTax (level := .local)
        (base := ti)
        (statute := s!"Chicago Mun. Code Ch. 3-28 (1.25% of titled tangible personal property purchased outside Chicago for use in Chicago; purchases {ti}); City of Chicago, IL; 2026")]
      else []
    c1 ++ c2

def chicagoUseF : Family :=
  { name := "5105 Chicago personal property use taxes (Chicago Mun. Code Ch. 3-27, Ch. 3-28)",
    covers := [],
    run := fun _ g _ => chicagoUseCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard chicagoNonTitledUseTax 7500 == 50
#guard chicagoNonTitledUseTax 2500 == 0
#guard chicagoTitledUseTax 8000 == 100

/-! ## Delaware municipal event surcharge and local lodging tax (Wilmington / municipalities > 50,000), 2026 (uso71)
Sub-national level: Delaware municipality with population > 50,000 (e.g., City of Wilmington, DE).
Official source read (fetched 2026-12-04):
- Delaware Code Online, Title 22, Ch. 9 (https://delcode.delaware.gov/title22/c009/index.html,
  sha256 5bb407f80dfdc177710aecb92bdae3c1ae210610344a3c194a61c52f600b53d5):
  - 22 Del. C. § 907(a): "Any municipality with a population greater than 50,000 may impose, by duly enacted
    ordinance, a surcharge of up to $2.50 on any admission fee of more than $10 that is charged for admission to
    any sporting, cultural, amusement, athletic, recreational or other entertainment event that is held within the
    boundaries of the municipality..."
  - 22 Del. C. § 907(b): exempts "events held by educational institutions..." and "events organized for the purpose
    of fund raising for political campaigns for public office."
  - 22 Del. C. § 908: "Any municipality with a population greater than 50,000 may impose, by duly enacted ordinance,
    a local lodging tax of no more than 3 percent of the rent, in addition to the amount imposed by the State, for
    any room or rooms in a hotel, motel or tourist home, as defined in § 6101 of Title 30..."
Conditions: municipality > 50,000 pop with enacted ordinance rate (input object `deMunicipalEventLodging` with
`enactedSurchargeCents` capped at 250 cents / $2.50 and `enactedLodgingRateBp` capped at 300 bp / 3%); admission
threshold > $10 (modelled); educational/political fundraising exemption via `exemptEvent` (input flag).
Tax year in force: 2026. -/

def deMuniEventSurcharge (admissionFee tickets enactedCents : Int) (exemptEvent : Bool) : Int :=
  if exemptEvent || admissionFee ≤ 10 || tickets ≤ 0 || enactedCents ≤ 0 then 0
  else
    let capCents := min 250 enactedCents
    divR .halfUp (tickets * capCents) 100

def deMuniLodgingTax (rent enactedBp : Int) : Int :=
  if rent ≤ 0 || enactedBp ≤ 0 then 0
  else
    let capBp := min 300 enactedBp
    divR .halfUp (rent * capBp) 10000

def deMuniEventLodgingCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match optSubObj g "deMunicipalEventLodging" with
  | none => []
  | some o =>
    let fee := pos (TaxKernel.K.«admissionFee».int o)
    let tix := if TaxKernel.K.«tickets».hasEntry o then pos (TaxKernel.K.«tickets».int o) else 1
    let scCents := pos (TaxKernel.K.«enactedSurchargeCents».int o)
    let exempt := TaxKernel.K.«exemptEvent».bool o
    let rent := pos (TaxKernel.K.«lodgingRent».int o)
    let lodgBp := pos (TaxKernel.K.«enactedLodgingRateBp».int o)
    let evTax := deMuniEventSurcharge fee tix scCents exempt
    let loTax := deMuniLodgingTax rent lodgBp
    let c1 := if TaxKernel.K.«admissionFee».hasEntry o || TaxKernel.K.«enactedSurchargeCents».hasEntry o then
      [flatCharge .salesTax "Delaware municipal event surcharge" evTax (level := .local)
        (base := tix)
        (statute := s!"22 Del. C. § 907 (municipality >50,000 pop, e.g. Wilmington, DE; up to $2.50 surcharge per admission >$10; fee {fee}, tickets {tix}, enacted {min 250 scCents} cents); 2026")]
      else []
    let c2 := if TaxKernel.K.«lodgingRent».hasEntry o || TaxKernel.K.«enactedLodgingRateBp».hasEntry o then
      [flatCharge .salesTax "Delaware municipal local lodging tax" loTax (level := .local)
        (base := rent)
        (statute := s!"22 Del. C. § 908 (municipality >50,000 pop, e.g. Wilmington, DE; local lodging tax up to 3% of hotel/motel/tourist home rent; rent {rent}, enacted {min 300 lodgBp} bp); 2026")]
      else []
    c1 ++ c2

def deMuniEventLodgingF : Family :=
  { name := "5106 Delaware municipal event surcharge and lodging tax (22 Del. C. §§ 907, 908)",
    covers := [],
    run := fun _ g _ => deMuniEventLodgingCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard deMuniEventSurcharge 50 4 250 false == 10
#guard deMuniEventSurcharge 10 4 250 false == 0
#guard deMuniEventSurcharge 50 4 250 true == 0
#guard deMuniEventSurcharge 50 4 400 false == 10
#guard deMuniLodgingTax 1000 300 == 30
#guard deMuniLodgingTax 1000 500 == 30

/-! ## Indiana municipal motor vehicle wheel tax (Ind. Code § 6-3.5-11), 2026 (uso71)
Sub-national level: adopting Indiana municipalities (15 municipalities listed in Indiana BMV schedule).
Official sources read (fetched 2026-12-04):
- Indiana BMV Excise Tax Information page
  (https://www.in.gov/bmv/fees-taxes/vehicle-registration-fees-and-taxes/excise-tax-information/,
  sha256 7eca5071cf5ff12494fe755d4f0b3e8f3a6c18ca58c0b4498300ef676a46e0b3), linking directly to:
- Indiana BMV Municipal Surtax and Wheel Tax workbook
  (https://www.in.gov/bmv/fees-taxes/files/MunicipalSurandWheelTax.xlsx, modified 2025-04-28,
  sha256 43da44af4a0d64bd3c495b9876ec6afe815dd8d7835f7b25633713db7aeef4fc), Section II (Wheel Tax).
Published municipal annual rates (in cents):
- Boonville: truck/semitractor/bus $25.00 (2500c); trailer/rv/semitrailer $7.50 (750c)
- Crown Point, Dyer, Gary, LaPorte, New Haven, Noblesville: all 6 classes $40.00 (4000c)
- Fishers, Plainfield: all 6 classes $25.00 (2500c)
- Fort Wayne, Merrillville, Portage, Valparaiso: truck/semitrailer/semitractor/bus $40.00 (4000c); trailer/rv $12.50 (1250c)
- Greencastle: truck/rv/semitrailer/semitractor/bus $40.00 (4000c); trailer $10.00 (1000c)
- Munster: truck/rv/semitrailer/semitractor/bus $40.00 (4000c); trailer $20.00 (2000c)
- School Bus (`school_bus`) and Church Bus (`church_bus`): exempt ($0) across all adopting municipalities.
Conditions: municipality listed in BMV schedule and non-exempt wheel-tax vehicle class (truck >11,000 lbs,
trailer, rv, semitrailer, semitractor, bus) via input object `inMunicipalWheelTax`; county wheel tax and
municipal excise surtax on passenger cars are separate provisions. Tax year in force: 2026. -/

def inMuniWheelRateCents (muni rawCls : String) : Int :=
  let m := muni.toLower
  let c := rawCls.toLower
  if c == "school_bus" || c == "church_bus" then 0
  else
    let valid6 := c == "truck" || c == "trailer" || c == "rv" || c == "semitrailer" || c == "semitractor" || c == "bus"
    if !valid6 then 0
    else if m == "boonville" then
      if c == "trailer" || c == "rv" || c == "semitrailer" then 750 else 2500
    else if m == "crown point" || m == "dyer" || m == "gary" || m == "laporte" || m == "la porte" || m == "new haven" || m == "noblesville" then
      4000
    else if m == "fishers" || m == "plainfield" then
      2500
    else if m == "fort wayne" || m == "merrillville" || m == "portage" || m == "valparaiso" then
      if c == "trailer" || c == "rv" then 1250 else 4000
    else if m == "greencastle" then
      if c == "trailer" then 1000 else 4000
    else if m == "munster" then
      if c == "trailer" then 2000 else 4000
    else 0

def inMuniWheelCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match optSubObj g "inMunicipalWheelTax" with
  | none => []
  | some o =>
    let muni := TaxKernel.K.«municipality».str o
    let cls := TaxKernel.K.«vehicleClass».str o
    let cnt := if TaxKernel.K.«count».hasEntry o then pos (TaxKernel.K.«count».int o) else 1
    let rateCents := inMuniWheelRateCents muni cls
    let due := divR .halfUp (cnt * rateCents) 100
    [flatCharge .useOfGoods "Indiana municipal motor vehicle wheel tax" due (level := .local)
      (base := cnt)
      (statute := s!"Ind. Code § 6-3.5-11 (Indiana BMV Municipal Surtax and Wheel Tax schedule; municipality {muni}, class {cls}, {rateCents} cents/vehicle, count {cnt}); 2026")]

def inMuniWheelF : Family :=
  { name := "5107 Indiana municipal motor vehicle wheel tax (Ind. Code § 6-3.5-11)",
    covers := [],
    run := fun _ g _ => inMuniWheelCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard inMuniWheelRateCents "Crown Point" "truck" == 4000
#guard inMuniWheelRateCents "Fort Wayne" "rv" == 1250
#guard inMuniWheelRateCents "Greencastle" "trailer" == 1000
#guard inMuniWheelRateCents "Munster" "trailer" == 2000
#guard inMuniWheelRateCents "Boonville" "truck" == 2500
#guard inMuniWheelRateCents "Boonville" "trailer" == 750
#guard inMuniWheelRateCents "Fishers" "bus" == 2500
#guard inMuniWheelRateCents "Crown Point" "school_bus" == 0

/-! ## Oregon 2026 additional state and local taxes (uso75, 4 Dec 2026)

Official sources read and hashed:
1. City of Portland Revenue Division, Personal Tax Information (https://www.portland.gov/revenue/personal-tax,
   sha256 2b2093d1eb897a40):
   - Metro SHS & Multnomah PFA payroll withholding (Metro Code ch. 7.05/7.06; MCC ch. 11):
     "Starting in January of 2022, Metro employers are required to withhold the tax through payroll deductions
     for employees who earn more than $200,000 annually or for employees who opt into having the tax withheld."
     Same rule for Multnomah County PFA. 2026 thresholds: Metro SHS 1% over $128,000 (S/MFS) / $205,000 (MFJ/HOH/QSS);
     Multnomah PFA 1.5% over $125,000/$200,000 plus 1.5% over $250,000/$400,000.
   Conditions: `g.year == 2026`, `usState == "OR"`, `orLocalWithholding = true`, `county`/`metroDistrict`,
   annual wages > $200,000 or `optInWithholding = true`.
2. City of Portland Revenue Division, Business Tax Filing and Payment Information
   (https://www.portland.gov/revenue/business-tax, sha256 b7e5c57e37764a05), Portland City Code 7.02.500
   (sha256 564f94e4c10428c9) & 7.02.545 (sha256 00c5a9017d3cf084):
   - City of Portland Business License Tax (PCC ch. 7.02): "City of Portland Business License Tax rate: 2.6%",
     $100 minimum tax; exempt if gross receipts from all business activities everywhere < "$75,000 for tax years
     beginning on or after January 1, 2026 and prior to January 1, 2027" or only residential rentals < 10 units
     or ORS 317.080 nonprofit.
   - Multnomah County Business Income Tax (MCC ch. 12): "Multnomah County Business Income Tax rate: 2%";
     exempt if gross receipts everywhere < "$100,000" or only residential rentals < 10 units or ORS 317.080 nonprofit.
   - Metro SHS Business Income Tax (Metro Code ch. 7.05, 7.07): "Metro Supporting Housing Services (SHS) Business
     Income Tax rate: 1%"; exempt if gross receipts everywhere <= "$5,000,000" or sole proprietor/disregarded entity
     or ORS 317.080 nonprofit.
3. City of Portland Revenue Division, Clean Energy Surcharge (https://www.portland.gov/revenue/clean-energy-surcharge,
   sha256 64974be49a756707), Heavy Vehicle Use Tax (https://www.portland.gov/revenue/heavy-vehicle-use-tax,
   sha256 f9dc433fc39a807f), Residential Rental Registration Fee
   (https://www.portland.gov/revenue/residential-rental-registration-fee, sha256 9138595b7f0785b5), Arts Education Tax
   (https://www.portland.gov/revenue/arts-tax, sha256 132bbf525d79a187):
   - CES (PCC 7.02.500(F)): 1% on Portland retail sales for retailers with >= $1,000,000,000 total gross income/retail
     sales everywhere and >= $500,000 Portland gross income/retail sales.
   - HVT (PCC 7.02.500; Ord. 191615): "2024 through 2027 2.6% of the taxpayer's total Oregon Weight-Mile Tax";
     "The minimum Heavy Vehicle Use Tax due for a tax year is $100."
   - RRR Fee (PCC 7.02.890): "$70" per residential rental unit (2023-2025 schedule published on portland.gov; carried
     for 2026 pending subsequent council update).
   - Arts Education Tax (PCC ch. 5.73): 2026: "For tax year 2026, the income thresholds are: $20,000 in Oregon taxable
     income if filing as single or married filing separately; or $40,000 in Oregon taxable income if filing as married
     filing jointly, qualifying surviving spouse, or head of household." "Single, married filing separately, qualifying
     surviving spouse, or head of household: $50"; "Married filing jointly: $100".
4. Oregon Revised Statutes §§ 118.145 & 118.010 (https://oregon.public.law/statutes/ors_118.145 sha256 512054de6de7d92d;
   ors_118.010 sha256 5733a4e531f3f7dd; as amended by 2023 c.286 §2, 2025 c.577 §1 HB 3630, 2025 c.595 §1 SB 485):
   - ORS 118.145(9) natural resource property exemption up to $15,000,000; disallowed if ORS 118.140 credit claimed
     (ORS 118.145(8)); small forestland owner 10 to <5,000 acres & 5-yr active management (ORS 118.145(1)(j), (3)).
   - ORS 118.010(3)(b)(B) reduces Oregon taxable estate by ORS 118.145 exemption; ORS 118.010(4) brackets over $1,000,000;
     ORS 118.010(5) out-of-state property apportionment excludes ORS 118.145 exemption from both numerator and denominator.
5. Oregon Revised Statutes §§ 825.474 & 825.476 (ors_825.474 sha256 6391e608237b99cc; ors_825.476 sha256 49998c08eefc208c):
   - Heavy vehicle weight-mile tax for vehicles over 26,000 lbs; 2026 baseline ORS 825.476 Tables A (26,001-80,000 lbs)
     and B (80,001-105,500 lbs by 5/6/7/8/9+ axles), rates in tenths of a mill per mile (per 10,000 USD/mile).
     (HB 3991 rate change delayed to July 2027.)
-/

def isPortlandOr (j : Json) : Bool :=
  TaxKernel.K.«usState».str j == "OR" &&
    (let c := (TaxKernel.K.«city».str j).toLower; c == "portland" || c == "city of portland")

def orSrcJson (g : CanonGlobal) : Json :=
  if g.entity == .company then g.raw.getObjValD TaxKernel.K.«company».name else hr g

def orLocalWithholdingCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let src := orSrcJson g
  if TaxKernel.K.«usState».str src != "OR" || !TaxKernel.K.«orLocalWithholding».bool src then [] else
  let wages :=
    if TaxKernel.K.«wages».hasEntry src then pos (TaxKernel.K.«wages».int src)
    else if TaxKernel.K.«employeeWages».hasEntry src then pos (TaxKernel.K.«employeeWages@amount».int src)
    else isum (g.household.adults.map (fun a => pos a.wages))
  let optIn := TaxKernel.K.«optInWithholding».bool src
  if wages ≤ 200000 && !optIn then [] else
  let fs := (TaxKernel.K.«filingStatus».str src).toUpper
  let joint := fs == "MFJ" || fs == "MARRIED_JOINT" || fs == "HOH" || fs == "HEAD_OF_HOUSEHOLD"
    || fs == "QSS" || fs == "QW" || (fs == "" && g.entity != .company && g.household.married)
  let pfa : List Charge :=
    if !isMultnomah src then [] else
    let t1 : Int := if joint then 200000 else 125000
    let t2 : Int := if joint then 400000 else 250000
    let wh := divR .down (pos (wages - t1) * 15) 1000 + divR .down (pos (wages - t2) * 15) 1000
    if wh == 0 then [] else
    [flatCharge .payroll "Multnomah County Preschool for All employer payroll withholding" wh
      (level := .local) (bearer := .entity) (base := wages)
      (statute := s!"Multnomah County Code ch. 11 (Preschool for All employer payroll withholding: mandatory > $200,000 or opt-in; 1.5% over ${t1}, +1.5% over ${t2}); 2026")]
  let shs : List Charge :=
    if !isMetro src then [] else
    let ex : Int := if joint then 205000 else 128000
    let wh := divR .down (pos (wages - ex)) 100
    if wh == 0 then [] else
    [flatCharge .payroll "Metro supportive housing services employer payroll withholding" wh
      (level := .local) (bearer := .entity) (base := wages)
      (statute := s!"Metro Code ch. 7.05 / 7.06 (SHS employer payroll withholding: mandatory > $200,000 or opt-in; 1% over ${ex}); 2026")]
  pfa ++ shs

def orLocalBusinessCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let src := orSrcJson g
  if TaxKernel.K.«usState».str src != "OR" then [] else
  let hasGr := TaxKernel.K.«grossReceipts».hasEntry src
  let gr := pos (TaxKernel.K.«grossReceipts».int src)
  let rentalEx := TaxKernel.K.«onlyResidentialRentals».bool src && TaxKernel.K.«rentalUnits».int src < 10
  let nonprofitEx := TaxKernel.K.«nonprofitOrs317080».bool src
  let pdx : List Charge :=
    if !isPortlandOr src || !(TaxKernel.K.«netBusinessIncome».hasEntry src || TaxKernel.K.«portlandNetIncome».hasEntry src) then [] else
    let net := if TaxKernel.K.«portlandNetIncome».hasEntry src then pos (TaxKernel.K.«portlandNetIncome».int src) else pos (TaxKernel.K.«netBusinessIncome».int src)
    let exempt := (hasGr && gr < 75000) || rentalEx || nonprofitEx
    let due := if exempt then 0 else max 100 (divR .halfUp (net * 26) 1000)
    [flatCharge .cit "Portland Business License Tax" due (level := .local) (bearer := .entity) (base := net)
      (statute := "Portland City Code §§ 7.02.500, 7.02.545 (2.6% of net income, $100 minimum; exempt if gross receipts < $75,000 in 2026); 2026")]
  let mult : List Charge :=
    if !isMultnomah src || !(TaxKernel.K.«netBusinessIncome».hasEntry src || TaxKernel.K.«multnomahNetIncome».hasEntry src) then [] else
    let net := if TaxKernel.K.«multnomahNetIncome».hasEntry src then pos (TaxKernel.K.«multnomahNetIncome».int src) else pos (TaxKernel.K.«netBusinessIncome».int src)
    let exempt := (hasGr && gr < 100000) || rentalEx || nonprofitEx
    let due := if exempt then 0 else divR .halfUp (net * 2) 100
    [flatCharge .cit "Multnomah County Business Income Tax" due (level := .local) (bearer := .entity) (base := net)
      (statute := "Multnomah County Code ch. 12 (2% of net income; exempt if gross receipts < $100,000 or < 10 residential rental units); 2026")]
  let metro : List Charge :=
    if !isMetro src || !(TaxKernel.K.«netBusinessIncome».hasEntry src || TaxKernel.K.«metroNetIncome».hasEntry src) then [] else
    let net := if TaxKernel.K.«metroNetIncome».hasEntry src then pos (TaxKernel.K.«metroNetIncome».int src) else pos (TaxKernel.K.«netBusinessIncome».int src)
    let isSoleProp := TaxKernel.K.«soleProprietor».bool src || (TaxKernel.K.«entityType».str src).toLower == "soleproprietor"
    let exempt := (hasGr && gr ≤ 5000000) || isSoleProp || nonprofitEx
    let due := if exempt then 0 else divR .halfUp net 100
    [flatCharge .cit "Metro SHS Business Income Tax" due (level := .local) (bearer := .entity) (base := net)
      (statute := "Metro Code ch. 7.05, 7.07 (1% of net income; exempt if gross receipts <= $5,000,000 or sole proprietor); 2026")]
  pdx ++ mult ++ metro

def portlandSpecialCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let src := orSrcJson g
  if !isPortlandOr src then [] else
  let ces : List Charge :=
    if !TaxKernel.K.«portlandRetailSales».hasEntry src then [] else
    let totalGr := pos (TaxKernel.K.«grossReceipts».int src)
    let pdxSales := pos (TaxKernel.K.«portlandRetailSales».int src)
    let due := if totalGr ≥ 1000000000 && pdxSales ≥ 500000 then divR .halfUp pdxSales 100 else 0
    [flatCharge .salesTax "Portland Clean Energy Surcharge" due (level := .local) (bearer := .entity) (base := pdxSales)
      (statute := "Portland City Code § 7.02.500(F) (1% surcharge on Portland retail sales for retailers >= $1B total and >= $500k Portland); 2026")]
  let hvt : List Charge :=
    if !TaxKernel.K.«oregonWeightMileTax».hasEntry src then [] else
    let wmt := pos (TaxKernel.K.«oregonWeightMileTax».int src)
    let due := if wmt > 0 || TaxKernel.K.«operatesHeavyVehicle».bool src then max 100 (divR .halfUp (wmt * 26) 1000) else 0
    [flatCharge .useOfGoods "Portland Heavy Vehicle Use Tax" due (level := .local) (bearer := .entity) (base := wmt)
      (statute := "Portland City Code § 7.02.500, Ord. 191615 (2024-2027: 2.6% of Oregon weight-mile tax, $100 minimum); 2026")]
  let rrr : List Charge :=
    if !TaxKernel.K.«portlandRentalUnits».hasEntry src then [] else
    let units := pos (TaxKernel.K.«portlandRentalUnits».int src)
    let due := if units > 0 && !TaxKernel.K.«rrrExempt».bool src then units * 70 else 0
    [flatCharge .propertyOther "Portland Residential Rental Registration Fee" due (level := .local) (bearer := .entity) (base := units)
      (statute := "Portland City Code § 7.02.890 ($70 per residential rental unit); 2026")]
  let arts : List Charge :=
    if g.entity == .company || !TaxKernel.K.«portlandArtsTax».bool (hr g) then [] else
    let h := hr g
    let fs := (TaxKernel.K.«filingStatus».str h).toUpper
    let isMfj := fs == "MFJ" || fs == "MARRIED_JOINT" || (fs == "" && g.household.married)
    let isHohQss := fs == "HOH" || fs == "HEAD_OF_HOUSEHOLD" || fs == "QSS" || fs == "QW"
    let orTI := if TaxKernel.K.«oregonTaxableIncome».hasEntry h then pos (TaxKernel.K.«oregonTaxableIncome».int h) else orTaxableIncome g
    let due : Int :=
      if isMfj then (if orTI > 40000 then 100 else 0)
      else if isHohQss then (if orTI > 40000 then 50 else 0)
      else (if orTI > 20000 then 50 else 0)
    [flatCharge .other "Portland Arts Education Tax" due (level := .local) (base := orTI)
      (statute := "Portland City Code ch. 5.73 (2026: $50 S/MFS > $20,000 or HOH/QSS > $40,000; $100 MFJ > $40,000 Oregon taxable income); 2026")]
  ces ++ hvt ++ rrr ++ arts

def orEstateTaxTable (te : Int) : Int :=
  if te < 1000000 then 0
  else if te < 1500000 then divR .halfUp ((te - 1000000) * 1000) 10000
  else if te < 2500000 then 50000 + divR .halfUp ((te - 1500000) * 1025) 10000
  else if te < 3500000 then 152500 + divR .halfUp ((te - 2500000) * 1050) 10000
  else if te < 4500000 then 257500 + divR .halfUp ((te - 3500000) * 1100) 10000
  else if te < 5500000 then 367500 + divR .halfUp ((te - 4500000) * 1150) 10000
  else if te < 6500000 then 482500 + divR .halfUp ((te - 5500000) * 1200) 10000
  else if te < 7500000 then 602500 + divR .halfUp ((te - 6500000) * 1300) 10000
  else if te < 8500000 then 732500 + divR .halfUp ((te - 7500000) * 1400) 10000
  else if te < 9500000 then 872500 + divR .halfUp ((te - 8500000) * 1500) 10000
  else 1022500 + divR .halfUp ((te - 9500000) * 1600) 10000

def orEstateNrCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity == .company then [] else
  let h := hr g
  let j := if TaxKernel.K.«usOrNaturalResourceExemption».hasEntry g.raw then g.raw else h
  if !TaxKernel.K.«usOrNaturalResourceExemption».hasEntry j then [] else
  let st := if TaxKernel.K.«usState».str j != "" then TaxKernel.K.«usState».str j else TaxKernel.K.«usState».str h
  if st != "OR" then [] else
  let grossEst :=
    if TaxKernel.K.«grossEstate».hasEntry j then pos (TaxKernel.K.«grossEstate».int j)
    else if TaxKernel.K.«federalTaxableEstate».hasEntry j then pos (TaxKernel.K.«federalTaxableEstate».int j)
    else isum (g.transfers.map (fun t => pos t.value))
  let fedTaxable :=
    if TaxKernel.K.«federalTaxableEstate».hasEntry j then pos (TaxKernel.K.«federalTaxableEstate».int j)
    else pos (grossEst - pos (TaxKernel.K.«estateDeductions».int j))
  let rawNr := pos (TaxKernel.K.«usOrNaturalResourceExemption».int j)
  let forestOk := !TaxKernel.K.«isForestland».bool j ||
    ((if TaxKernel.K.«forestlandAcres».hasEntry j then (let ac := TaxKernel.K.«forestlandAcres».int j; ac ≥ 10 && ac < 5000) else true)
      && TaxKernel.K.«activeForestManagement».bool j true)
  let qualOk := !TaxKernel.K.«claimOrs118140Credit».bool j && TaxKernel.K.«qualifyingFamilyMember».bool j true && forestOk
  let nrExempt := if qualOk then min 15000000 (min rawNr fedTaxable) else 0
  let orTaxable := pos (fedTaxable - nrExempt)
  let rawTax := orEstateTaxTable orTaxable
  let oos := pos (TaxKernel.K.«outOfStateProperty».int j)
  let denom := pos (grossEst - nrExempt)
  let due := if oos > 0 && denom > 0 then divR .halfUp (rawTax * pos (grossEst - oos - nrExempt)) denom else rawTax
  [flatCharge .estate "Oregon estate tax (with ORS 118.145 natural resource property exemption)" due
    (level := .state) (base := orTaxable)
    (statute := s!"ORS §§ 118.010, 118.145 (2023 c.286 §2; 2025 c.577 §1; 2025 c.595 §1; natural resource exemption ${nrExempt} up to $15,000,000); 2026")]

/-- ORS 825.476 baseline Table A (26,001-80,000 lbs) and Table B (80,001-105,500 lbs by axles 5..9+),
rates in tenths of a mill per mile (i.e. 1 unit = $0.0001/mile). -/
def orWeightMileRateMills10 (wt : Int) (axles : Int) : Int :=
  if wt ≤ 26000 then 0
  else if wt ≤ 80000 then
    let tblA : List (Int × Int) :=
      [(28000, 764), (30000, 809), (32000, 846), (34000, 884), (36000, 918), (38000, 966),
       (40000, 1002), (42000, 1038), (44000, 1077), (46000, 1113), (48000, 1149), (50000, 1187),
       (52000, 1231), (54000, 1277), (56000, 1325), (58000, 1380), (60000, 1443), (62000, 1517),
       (64000, 1601), (66000, 1693), (68000, 1813), (70000, 1941), (72000, 2069), (74000, 2187),
       (76000, 2300), (78000, 2411), (80000, 2512)]
    match tblA.find? (fun (hi, _) => wt ≤ hi) with
    | some (_, r) => r
    | none => 2512
  else if wt ≤ 105500 then
    let tblB : List (Int × Int × Int × Int × Int × Int) :=
      [(82000, 2594, 2373, 2218, 2107, 1987),
       (84000, 2678, 2411, 2254, 2134, 2014),
       (86000, 2758, 2466, 2291, 2161, 2042),
       (88000, 2852, 2520, 2327, 2199, 2069),
       (90000, 2962, 2584, 2365, 2235, 2107),
       (92000, 3090, 2659, 2399, 2271, 2144),
       (94000, 3230, 2731, 2438, 2308, 2172),
       (96000, 3377, 2815, 2483, 2346, 2207),
       (98000, 3533, 2917, 2539, 2384, 2245),
       (100000, 0, 3025, 2594, 2428, 2281),
       (102000, 0, 0, 2649, 2483, 2319),
       (104000, 0, 0, 2705, 2539, 2365),
       (105500, 0, 0, 2777, 2594, 2411)]
    match tblB.find? (fun (hi, _, _, _, _, _) => wt ≤ hi) with
    | none => 0
    | some (_, r5, r6, r7, r8, r9) =>
      if axles ≤ 5 then r5
      else if axles == 6 then r6
      else if axles == 7 then r7
      else if axles == 8 then r8
      else r9
  else 0

def orWeightMileCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let src := orSrcJson g
  if TaxKernel.K.«usState».str src != "OR" || !TaxKernel.K.«weightMileMiles».hasEntry src then [] else
  let miles := pos (TaxKernel.K.«weightMileMiles».int src)
  let wt := pos (TaxKernel.K.«declaredWeightLbs».int src)
  let axles := TaxKernel.K.«axles».int src 5
  let rate := orWeightMileRateMills10 wt axles
  let due := divR .halfUp (miles * rate) 10000
  [flatCharge .useOfGoods "Oregon heavy vehicle weight-mile tax" due (level := .state) (bearer := .entity) (base := miles)
    (statute := s!"ORS §§ 825.474, 825.476 (weight-mile tax: {wt} lbs, {axles} axles, rate {rate} tenths of a mill/mi); 2026")]

/-! ### Lane Transit District, Oregon transit withholding penalty, and Metro SHS / Multnomah PFA compliance (2026)

Official sources read and hashed (uso54, Dec 2026):
1. Lane Transit District (https://www.ltd.org/about/transit-tax/, sha256 3a8cb5952baf5132...) & Oregon DOR
   (https://www.oregon.gov/dor/programs/businesses/Pages/Lane-County-Transit-District-Payroll-Tax.aspx, sha256 270e5ef5813dfbf0...):
   ORS 267.385; LTD Ord. 50 (Payroll Tax) & Ord. 51 (Self-Employment Tax).
   Verbatim: "The transit tax rate is 0.80% of the wages paid by an employer and the net earnings from self-employment
   for services performed within the LTD District boundary."
   Conditions (2026): usState == "OR" and district == "LTD" / "LaneTransit" / ltdDistrict = true (modelled);
   501(c)(3) / exempt employer flag `exemptEmployer` (input flag); self-employment $400 NESE exclusion and 92.35% IRC § 1402
   factor with optional `ltdSeShare` percent apportionment (modelled); hospital/household exclusions via input base.
2. Oregon DOR Statewide Transit Tax (https://www.oregon.gov/dor/programs/businesses/pages/statewide-transit-tax.aspx,
   sha256 56050b7f3fceb333...) & LTD page (sha256 3a8cb5952baf5132...): ORS 320.550.
   Verbatim: "We can assess penalties for knowingly failing to deduct and withhold the tax of $250 per employee,
   up to $25,000 for each tax period."
   Conditions (2026): usState == "OR", `knowingFailureToWithhold = true` (input flag), `employees` count (modelled).
3. City of Portland Revenue Division (https://www.portland.gov/revenue/personal-tax, sha256 21cd6a24e50a1db5...) &
   Multnomah County Code Ch. 11 (multco.us MCC Ch. 11 PDF, sha256 6ae699a66e110be2...): Metro Code Ch. 7.05; MCC §§ 11.540(D)-(F), 11.546(B).
   Verbatim: "You may be subject to a penalty for underpaying your tax liability if, by the original due date of the return,
   timely payments are not made which are either: At least 90% of the total tax balance due, or 100% of the prior year's
   tax liability paid by the original due date. If you did not satisfy either requirement, you will be charged an underpayment
   penalty of 5% of the unpaid tax, but not less than $5." "There is no quarterly underpayment interest assessed if:
   Quarterly estimated payments were not required because the total tax liability of the prior year was less than $1,000."
   "civil penalties of $500 per violation of Metro and Multnomah County tax codes."
   Conditions (2026): usState == "OR", isMetro / isMultnomah (modelled), explicit keys `priorYearTax`/`quarterlyPaid`
   and/or `civilViolations`/`frivolousPosition` (input flags; quarterly timing compliance represented by `quarterlyPaid`).
-/

def inLtd (j : Json) : Bool :=
  TaxKernel.K.«usState».str j == "OR" && ((TaxKernel.K.«district».str j).toUpper == "LTD"
    || TaxKernel.K.«district».str j == "LaneTransit" || TaxKernel.K.«ltdDistrict».bool j)

def ltdRate : Int := 8000 -- per 1,000,000 (0.80%), 2026

def ltdSe (nese : Int) : Int := divR .halfUp (pos (nese - 400) * ltdRate) 1000000

def ltdCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  if g.entity == .company then
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if !inLtd c || TaxKernel.K.«exemptEmployer».bool c then [] else
    let w := pos (TaxKernel.K.«ltdPayroll».int c (TaxKernel.K.«employerPayroll».int c (TaxKernel.K.«payroll».int c)))
    let tax := divR .halfUp (w * ltdRate) 1000000
    if tax == 0 then [] else
    [flatCharge .payroll "Lane Transit District employer payroll tax" tax (level := .local) (bearer := .entity) (base := w)
      (statute := "ORS 267.385; LTD Ord. 50 (0.80% of wages paid for services within the Lane Transit District); Lane County, OR; 2026")]
  else
    let h := hr g
    if !inLtd h then [] else
    let share : Int := max 0 (min 100 (TaxKernel.K.«ltdSeShare».int h 100))
    let adults := g.household.adults
    let neses : List Int :=
      if TaxKernel.K.«netSelfEmploymentEarnings».hasEntry h && adults.length <= 1 then [pos (TaxKernel.K.«netSelfEmploymentEarnings».int h)]
      else adults.map (fun a => divR .down (pos a.selfEmployment * 9235) 10000)
    let adjNeses := neses.map (fun n => divR .down (n * share) 100)
    let tax := isum (adjNeses.map ltdSe)
    if tax == 0 then [] else
    [flatCharge .payroll "Lane Transit District self-employment tax" tax (level := .local) (bearer := .entity) (base := isum adjNeses)
      (statute := "ORS 267.385; LTD Ord. 51 (0.80% of net earnings from self-employment over $400 within LTD); Lane County, OR; 2026")]

def orTransitPenaltyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let src := orSrcJson g
  if TaxKernel.K.«usState».str src != "OR" || !TaxKernel.K.«knowingFailureToWithhold».bool src then [] else
  let emps := pos (TaxKernel.K.«employees».int src)
  if emps == 0 then [] else
  let pen := min (emps * 250) 25000
  [flatCharge .payroll "Oregon statewide transit tax employer failure-to-withhold penalty" pen
    (level := .state) (bearer := .entity) (base := emps)
    (statute := "ORS 320.550 (knowingly failing to deduct and withhold statewide transit tax: $250 per employee, up to $25,000 per tax period); State of Oregon; 2026")]

def orLocalEstUnderpayPen (prior curr paid : Int) : Int :=
  if curr ≤ 0 || prior < 1000 || paid ≥ prior || paid * 100 ≥ curr * 90 then 0
  else
    let unpaid := pos (curr - paid)
    if unpaid == 0 then 0 else max 5 (divR .halfUp (unpaid * 5) 100)

def orLocalComplianceCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let src := orSrcJson g
  if TaxKernel.K.«usState».str src != "OR" then [] else
  let hasEst := TaxKernel.K.«priorYearTax».hasEntry src || TaxKernel.K.«quarterlyPaid».hasEntry src
  let hasCiv := TaxKernel.K.«civilViolations».hasEntry src || TaxKernel.K.«frivolousPosition».bool src
  if !hasEst && !hasCiv then [] else
  let prior := pos (TaxKernel.K.«priorYearTax».int src)
  let curr := if TaxKernel.K.«currentYearTax».hasEntry src then pos (TaxKernel.K.«currentYearTax».int src) else prior
  let paid := pos (TaxKernel.K.«quarterlyPaid».int src)
  let estPen := if hasEst then orLocalEstUnderpayPen prior curr paid else 0
  let civPen := pos (TaxKernel.K.«civilViolations».int src) * 500 + (if TaxKernel.K.«frivolousPosition».bool src then 500 else 0)
  let total := estPen + civPen
  if total == 0 then [] else
  let shs : List Charge :=
    if !isMetro src then [] else
    [flatCharge .pit "Metro supportive housing services compliance and estimated tax penalty" total
      (level := .local) (bearer := .entity) (base := curr)
      (statute := s!"Metro Code Ch. 7.05 (civil penalty $500/violation; estimated tax safe harbor 100% prior year or 90% current year, 5% min $5 underpayment penalty; est={estPen}, civ={civPen}); Portland Metro, OR; 2026")]
  let pfa : List Charge :=
    if !isMultnomah src then [] else
    [flatCharge .pit "Multnomah County Preschool for All compliance and estimated tax penalty" total
      (level := .local) (bearer := .entity) (base := curr)
      (statute := s!"Multnomah County Code Ch. 11 §§ 11.540(D)-(F), 11.546(B) (civil penalty $500/violation; estimated tax safe harbor 100% prior year or 90% current year, 5% min $5 underpayment penalty; est={estPen}, civ={civPen}); Multnomah County, OR; 2026")]
  shs ++ pfa

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ltdSe 100400 == 800
#guard ltdSe 400 == 0
#guard divR .halfUp (300000 * ltdRate) 1000000 == 2400
#guard min (20 * 250) 25000 == 5000
#guard min (120 * 250) 25000 == 25000
#guard orLocalEstUnderpayPen 1500 1500 1500 == 0
#guard orLocalEstUnderpayPen 2500 3000 1000 == 100
#guard orLocalEstUnderpayPen 2500 3000 2700 == 0
#guard orLocalEstUnderpayPen 900 2000 0 == 0

def orExtraF : Family :=
  { name := "1200/4300/5200 Oregon 2026 local business, withholding, Portland special, estate NR, weight-mile, LTD & compliance taxes",
    covers := [],
    run := fun _ g _ =>
      orLocalWithholdingCharges g ++ orLocalBusinessCharges g ++ portlandSpecialCharges g
        ++ orEstateNrCharges g ++ orWeightMileCharges g
        ++ ltdCharges g ++ orTransitPenaltyCharges g ++ orLocalComplianceCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard orEstateTaxTable 999999 == 0
#guard orEstateTaxTable 1500000 == 50000
#guard orEstateTaxTable 2000000 == 101250
#guard orEstateTaxTable 10000000 == 1102500
#guard orWeightMileRateMills10 26000 5 == 0
#guard orWeightMileRateMills10 80000 5 == 2512
#guard orWeightMileRateMills10 90000 6 == 2584
#guard orWeightMileRateMills10 105500 9 == 2411



/-!
## Wilmington, Delaware municipal earned income tax (22 Del. C. §§ 901-903) (uso72, 2026-12-04)

Official statute read:
- https://delcode.delaware.gov/title22/c009/index.html (fetched 2026-12-04):
  22 Del. C. § 901: "Any municipality of this State with a population in excess of 50,000 persons is hereby authorized
  to levy, assess and collect a tax for general revenue purposes on earned income of its residents and on any income
  earned within the city by persons not residing within such city but engaged or employed in any business, profession
  or occupation within such city."
  22 Del. C. § 902: "Any tax assessed within this tax shall not exceed 1.25 percent of the income of residents of such
  city per annum and 1.25 percent of the income of nonresidents earned within the city per annum."

Year in force: 2026 (guarded to `g.year == 2026`).
Conditions:
- `usState == "DE"` and `city` = Wilmington (modelled).
- Resident vs nonresident (`cityResident`/`resident` input flag, default true): residents taxed on earned income,
  nonresidents taxed on Wilmington-sourced earned income (`deCitySourceEarnings`, `citySourceIncome`, or prorated via
  `cityWorkDays`/`totalWorkDays`; input flags).
- Not modelled: city-level exemptions/deductions not stated in 22 Del. C. §§ 901-903.
-/

def normCityKey (city : String) : String :=
  ((city.trimAscii.toString.toLower).replace "." "").replace "  " " "

def householdEarnedBase (g : CanonGlobal) (h : Json) (explicitKey sourceKey : String) (res : Bool) : Int :=
  let adultEarned := isum (g.household.adults.map (fun a => pos a.wages + pos a.selfEmployment))
  let earned :=
    (if adultEarned > 0 then adultEarned else pos (TaxKernel.K.«wages».int h) + pos (TaxKernel.K.«selfEmployment».int h))
    + pos (TaxKernel.K.«businessNetProfits».int h)
  if hasK h explicitKey then pos (intField h explicitKey)
  else if res then earned
  else if hasK h sourceKey then pos (intField h sourceKey)
  else if TaxKernel.K.«citySourceIncome».hasEntry h then pos (TaxKernel.K.«citySourceIncome».int h)
  else if TaxKernel.K.«cityWorkDays».hasEntry h && TaxKernel.K.«totalWorkDays».hasEntry h && TaxKernel.K.«totalWorkDays».int h > 0 then
    let wd := min (pos (TaxKernel.K.«cityWorkDays».int h)) (pos (TaxKernel.K.«totalWorkDays».int h))
    divR .halfUp (earned * wd) (pos (TaxKernel.K.«totalWorkDays».int h))
  else earned

def wilmingtonDeEitCalc (base : Int) : Int := divR .halfUp (pos base * 125) 10000

def wilmingtonDeEitCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity == .company then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "DE" then [] else
  let ck := normCityKey (TaxKernel.K.«city».str h)
  if ck != "wilmington" && ck != "city of wilmington" then [] else
  let res := TaxKernel.K.«cityResident».bool h (TaxKernel.K.«resident».bool h true)
  let base := householdEarnedBase g h "deCityEarnings" "deCitySourceEarnings" res
  let due := wilmingtonDeEitCalc base
  [flatCharge .pit "Wilmington DE municipal earned income tax" due (level := .local) (base := base)
    (statute := s!"22 Del. C. §§ 901-903 (City of Wilmington, DE; 1.25% municipal earned income tax, {if res then "resident" else "nonresident city-sourced"}); {g.year}")]

def wilmingtonDeEitF : Family :=
  { name := "1152 Wilmington DE municipal earned income tax (22 Del. C. §§ 901-903)",
    covers := [],
    run := fun _ g _ => wilmingtonDeEitCharges g }

/-!
## Pennsylvania Act 511 municipal earned income tax (53 P.S. §§ 6924.301.1, 6924.311(3)) (uso72, 2026-12-04)

Official statute read:
- https://www.legis.state.pa.us/WU01/LI/LI/US/HTM/1965/0/0511..HTM (Local Tax Enabling Act, Act 511 of 1965,
  fetched 2026-12-04):
  Section 311(3): "Limitations on Rates of Specific Taxes.--No taxes levied under the provisions of this chapter shall
  be levied by any political subdivision on the following subjects exceeding the rates specified in this section: ...
  (3) On wages, salaries, commissions and other earned income of individuals, one percent."
- https://dced.pa.gov/local-government/local-income-tax-information/local-withholding-tax-faqs/ (fetched 2026-12-04):
  explains Act 511 resident/nonresident earned income tax withholding across Pennsylvania municipalities outside
  Philadelphia (which levies under the Sterling Act, Phila. Code §§ 19-1502, 19-1503, modelled in UsGlobal/Usb4gTaxes).

Year in force: 2026 (guarded to `g.year == 2026`).
Conditions:
- `usState == "PA"` and non-empty `city` other than Philadelphia (modelled).
- Rate: statutory Act 511 1.00% (`100` bp) default; optional `localEitRateBp` input flag for municipalities/school
  districts levying a combined or home-rule rate above 1%.
- Resident vs nonresident (`cityResident`/`resident` input flag, default true).
-/

def paMuniEitCalc (base rateBp : Int) : Int := divR .halfUp (pos base * pos rateBp) 10000

def paMuniEitCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity == .company then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "PA" then [] else
  let rawCity := (TaxKernel.K.«city».str h).trimAscii.toString
  let ck := normCityKey rawCity
  if ck == "" || ck == "philadelphia" || ck == "phila" || ck == "city of philadelphia" then [] else
  let res := TaxKernel.K.«cityResident».bool h (TaxKernel.K.«resident».bool h true)
  let base := householdEarnedBase g h "paCityEarnings" "paCitySourceEarnings" res
  let rateBp := if TaxKernel.K.«localEitRateBp».hasEntry h then pos (TaxKernel.K.«localEitRateBp».int h) else 100
  let due := paMuniEitCalc base rateBp
  [flatCharge .pit s!"Pennsylvania municipal earned income tax ({rawCity})" due (level := .local) (base := base)
    (statute := s!"53 P.S. §§ 6924.301.1, 6924.311(3) (PA Act 511 municipal EIT, {rawCity}, PA; {rateBp} bp, {if res then "resident" else "nonresident"}); {g.year}")]

def paMuniEitF : Family :=
  { name := "1153 Pennsylvania Act 511 municipal earned income tax (53 P.S. §§ 6924.301.1, 6924.311(3))",
    covers := [],
    run := fun _ g _ => paMuniEitCharges g }

/-!
## Ohio municipal income taxes (Ohio Rev. Code § 718.04; CCA Tax Year 2026 schedule) (uso72, 2026-12-04)

Official source read:
- https://ccatax.ci.cleveland.oh.us/?p=taxrates (Central Collection Agency — City of Cleveland Division of Taxation,
  Tax Year 2026 municipal income tax rate and credit schedule, fetched 2026-12-04):
  2026 rows: Burton 1.00% (50% credit, 0.50% limit), Clayton 2.50% (100%, 2.50%), Cleveland 2.50% (100%, 2.50%),
  Dalton 1.50% (100%, 1.50%), Edon 1.75% (100%, 1.75%), Elida 0.75% (0%, 0%), Geneva-on-the-Lake 1.50% (100%, 1.00%),
  Grand Rapids 1.00% (50%, 0.50%), Grand River 2.00% (100%, 2.00%), Highland Hills 2.50% (100%, 2.50%),
  Linndale 2.00% (100%, 2.00%), Marble Cliff 2.00% (100%, 2.00%), Mentor-on-the-Lake 2.00% (100%, 2.00%),
  Montpelier 1.80% (100%, 1.80%), Munroe Falls 2.25% (100%, 2.25%), New Carlisle 1.50% (0%, 0%),
  New Madison 1.00% (100%, 1.00%), New Miami 1.75% (100%, 1.75%), New Paris 1.00% (100%, 0.50%),
  North Baltimore 1.00% (0%, 0%), North Randall 2.75% (100%, 2.75%), Oakwood (Paulding County) 1.00% (100%, 1.00%),
  Obetz 2.50% (100%, 2.50%), Orwell 1.50% (100%, 1.50%), Paulding 1.00% (0%, 0%), Phillipsburg 1.50% (100%, 1.00%),
  Pitsburg 1.00% (0%, 0%), Riverside 2.50% (100%, 2.50%), Rock Creek 1.00% (100%, 1.00%),
  Russells Point 1.00% (0%, 0%), Seville 1.00% (0%, 0%), Shreve 1.00% (100%, 0.50%), Somerset 1.00% (0%, 0%),
  South Russell 1.25% (75%, 0.94%), Union 1.50% (100%, 1.50%), West Milton 1.50% (0%, 0%).

Year in force: 2026 (guarded to `g.year == 2026`).
Conditions:
- `usState == "OH"` and `city` in the 2026 CCA table (modelled), or explicit `localRateBp` input flag for other Ohio
  municipalities (non-CCA cities without `localRateBp` emit no charge).
- Resident credit for tax paid to another municipality (`taxPaidOtherCity`, optional input flag, limited by `creditPct`
  and `creditLimitBp` from the CCA 2026 schedule).
- Not modelled: JEDD/JEDZ district splits, net-profit loss carryforwards, non-CCA municipal tables when `localRateBp`
  is omitted.
-/

/-- (display name, rateBp, creditPct [0..100], creditLimitBp) from CCA Tax Year 2026 schedule. -/
def ohCca2026Rate? (city : String) : Option (String × Int × Int × Int) :=
  match normCityKey city with
  | "burton" => some ("Burton", 100, 50, 50)
  | "clayton" => some ("Clayton", 250, 100, 250)
  | "cleveland" | "city of cleveland" => some ("Cleveland", 250, 100, 250)
  | "dalton" => some ("Dalton", 150, 100, 150)
  | "edon" => some ("Edon", 175, 100, 175)
  | "elida" => some ("Elida", 75, 0, 0)
  | "geneva-on-the-lake" | "geneva on the lake" => some ("Geneva-on-the-Lake", 150, 100, 100)
  | "grand rapids" => some ("Grand Rapids", 100, 50, 50)
  | "grand river" => some ("Grand River", 200, 100, 200)
  | "highland hills" => some ("Highland Hills", 250, 100, 250)
  | "linndale" => some ("Linndale", 200, 100, 200)
  | "marble cliff" => some ("Marble Cliff", 200, 100, 200)
  | "mentor-on-the-lake" | "mentor on the lake" => some ("Mentor-on-the-Lake", 200, 100, 200)
  | "montpelier" => some ("Montpelier", 180, 100, 180)
  | "munroe falls" => some ("Munroe Falls", 225, 100, 225)
  | "new carlisle" => some ("New Carlisle", 150, 0, 0)
  | "new madison" => some ("New Madison", 100, 100, 100)
  | "new miami" => some ("New Miami", 175, 100, 175)
  | "new paris" => some ("New Paris", 100, 100, 50)
  | "north baltimore" => some ("North Baltimore", 100, 0, 0)
  | "north randall" => some ("North Randall", 275, 100, 275)
  | "oakwood" | "oakwood (paulding county)" => some ("Oakwood", 100, 100, 100)
  | "obetz" => some ("Obetz", 250, 100, 250)
  | "orwell" => some ("Orwell", 150, 100, 150)
  | "paulding" => some ("Paulding", 100, 0, 0)
  | "phillipsburg" => some ("Phillipsburg", 150, 100, 100)
  | "pitsburg" => some ("Pitsburg", 100, 0, 0)
  | "riverside" => some ("Riverside", 250, 100, 250)
  | "rock creek" => some ("Rock Creek", 100, 100, 100)
  | "russells point" => some ("Russells Point", 100, 0, 0)
  | "seville" => some ("Seville", 100, 0, 0)
  | "shreve" => some ("Shreve", 100, 100, 50)
  | "somerset" => some ("Somerset", 100, 0, 0)
  | "south russell" => some ("South Russell", 125, 75, 94)
  | "union" => some ("Union", 150, 100, 150)
  | "west milton" => some ("West Milton", 150, 0, 0)
  | _ => none

def ohMuniIncomeCalc (base rateBp creditPct creditLimBp otherTax otherBase : Int) (res : Bool) : Int :=
  let gross := divR .halfUp (pos base * pos rateBp) 10000
  let cr :=
    if res && otherTax > 0 && creditPct > 0 && creditLimBp > 0 then
      let pctCr := divR .halfUp (pos otherTax * creditPct) 100
      let limCr := divR .halfUp (pos otherBase * creditLimBp) 10000
      min gross (min pctCr limCr)
    else 0
  pos (gross - cr)

def ohMuniIncomeCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity == .company then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "OH" then [] else
  let rawCity := (TaxKernel.K.«city».str h).trimAscii.toString
  let spec? : Option (String × Int × Int × Int) :=
    match ohCca2026Rate? rawCity with
    | some sp => some sp
    | none =>
      if rawCity != "" && TaxKernel.K.«localRateBp».hasEntry h then
        let r := pos (TaxKernel.K.«localRateBp».int h)
        let cp := TaxKernel.K.«localCreditPct».int h 100
        let cl := TaxKernel.K.«localCreditLimitBp».int h r
        some (rawCity, r, cp, cl)
      else none
  match spec? with
  | none => []
  | some (disp, rateBp, crPct, crLimBp) =>
    let res := TaxKernel.K.«cityResident».bool h (TaxKernel.K.«resident».bool h true)
    let base := householdEarnedBase g h "ohCityEarnings" "ohCitySourceEarnings" res
    let otherTax := pos (TaxKernel.K.«taxPaidOtherCity».int h)
    let otherBase := if TaxKernel.K.«otherCityTaxedIncome».hasEntry h then pos (TaxKernel.K.«otherCityTaxedIncome».int h) else base
    let due := ohMuniIncomeCalc base rateBp crPct crLimBp otherTax otherBase res
    [flatCharge .pit s!"Ohio municipal income tax ({disp})" due (level := .local) (base := base)
      (statute := s!"Ohio Rev. Code § 718.04; CCA Tax Year 2026 schedule ({disp}, OH; {rateBp} bp, {if res then "resident" else "nonresident"}); {g.year}")]

def ohMuniIncomeF : Family :=
  { name := "1154 Ohio municipal income tax (Ohio Rev. Code § 718.04; CCA 2026)",
    covers := [],
    run := fun _ g _ => ohMuniIncomeCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wilmingtonDeEitCalc 75000 == 938
#guard paMuniEitCalc 75000 100 == 750
#guard ohMuniIncomeCalc 75000 250 100 250 0 75000 true == 1875
#guard ohMuniIncomeCalc 75000 250 100 250 1500 75000 true == 375
#guard ohMuniIncomeCalc 75000 125 75 94 1500 75000 true == 233


/-!
## Pennsylvania school district earned income tax, Local Services Tax, and Philadelphia School Income Tax (uso77, 2026-12-04)

Official primary sources read (fetched 2026-12-04):
1. PA Act 511 of 1965 (Local Tax Enabling Act), https://www.legis.state.pa.us/WU01/LI/LI/US/HTM/1965/0/0511..HTM:
   - 53 P.S. § 6924.311(3) (Sec. 311(3)): "On wages, salaries, commissions and other earned income of individuals,
     one percent." Duplication sharing clause: "one-half of the rate, as above limited" (0.5% each for municipality
     and school district absent agreement or statutory exception).
   - 53 P.S. § 6924.301.1(f)(5) (Sec. 301.1(f)(5)) & § 6924.312: prohibits school districts of the 2nd, 3rd, and 4th
     classes from levying a tax on "salaries, wages, commissions, compensation and earned income of nonresidents".
   - 53 P.S. § 6924.311(8) & § 6924.301.1(f)(9)(vi): "The local services tax shall be no more than fifty-two dollars
     ($52) on each person for each calendar year"; school district share capped at "five dollars ($5)" unless grandfathered.
   - 53 P.S. § 6924.301.1(e)(1): mandatory low-income exemption for persons with earned income and net profits of
     "less than twelve thousand dollars ($12,000) in the calendar year" when combined LST exceeds ten dollars ($10).
2. PA Act 1 of 2006 (Taxpayer Relief Act), https://www.legis.state.pa.us/WU01/LI/LI/US/HTM/2006/1/0001..HTM:
   - 53 P.S. §§ 6926.321, 6926.322: authorizes voter-approved additional resident school district earned income tax
     above the Act 511 0.5% split to fund homestead and farmstead property tax exclusions.
3. PA Act 508 of 1961 (24 P.S. § 588.2), https://www.legis.state.pa.us/WU01/LI/LI/US/HTM/1961/0/0508..HTM, and
   PA DCED Taxation Manual (Nov 2022), https://dced.pa.gov/download/taxation-manual/ (Table: First Class A School
   Districts Potential Tax Sources): "Earned Income | 2 percent | 24 P.S. §§ 588.2 & 6-652.1(a)(2)" (School District
   of Pittsburgh separate statutory 2.0% resident EIT).
4. PA DCED Local Services Tax official page, https://dced.pa.gov/local-government/local-income-tax-information/local-services-tax/:
   confirms $52 annual cap, $5 school district cap, and mandatory $12,000 low-income exemption when combined LST > $10.
5. City of Philadelphia Tax Rate Schedule, https://www.phila.gov/documents/tax-rate-schedule/:
   "School Income Tax (School District): 2026 3.735% on unearned income; 2025 3.74% on unearned income"
   (53 P.S. § 16101; Phila. Code § 19-1804).

Years in force: 2025 and 2026 (guarded to `g.year == 2025 || g.year == 2026`).
Conditions:
- Philadelphia School Income Tax (flat household input without `paPhilaBusinessAndSchoolTax`): `usState == "PA"`,
  `city` = Philadelphia, resident (default true), unearned base (`dividends + shortTermCapGains + taxableUnearnedIncome`),
  2025 rate 3.74% (`3740`/100000), 2026 rate 3.735% (`3735`/100000).
- School District of Pittsburgh resident EIT: `usState == "PA"`, `schoolDistrict` = Pittsburgh, resident, 2.0% (`200` bp;
  overrideable via `sdEitRateBp`).
- Act 511 / Act 1 non-Philadelphia, non-Pittsburgh school district EIT: `usState == "PA"` and `schoolDistrict` or
  `workMunicipality` given. Nonresidents (`residentState != "" && residentState != "PA"`, or `schoolDistrictResident == false`
  / `resident == false`) owe $0 school district EIT and pay only municipal nonresident EIT (`muniNonresEitRateBp`, default
  statutory Act 511 `100` bp). Residents pay Act 511 standard 0.5% (`50` bp) split (overrideable via `sdEitRateBp`), plus
  optional Act 1 referendum additional rate (`act1SdEitRateBp`, input flag since local district referendum schedules vary).
  When `municipality` is also provided without `homeRuleException`, combined Act 511 municipal + school district rate is
  capped at 1.0% (`100` bp) with 50/50 sharing.
- PA Local Services Tax: triggered when `schoolDistrict` = Pittsburgh or any of `lstCombined`, `lstMuni`, `lstSd` is
  supplied; caps school district share at $5 unless `lstSdGrandfathered`, caps combined annual LST at $52, and applies the
  mandatory $12,000 low-income earned income exemption whenever combined LST > $10.
- Not modelled: per-district municipal/SD ordinance lookup table (PA DCED apps.dced.pa.gov timed out), interstate reciprocity
  credits, Philadelphia SIT exclusions for S-corp/mutual-fund specifics beyond supplied taxable unearned income.
-/

def paPhilaSitCalc (yr : Nat) (base : Int) : Int :=
  let rate : Int := if yr == 2025 then 3740 else 3735
  divR .halfUp (pos base * rate) 100000

def paLstCalc (earned muniLst sdLst combinedOpt : Int) (hasCombined grandfathered : Bool) : Int :=
  let effSd := if grandfathered then pos sdLst else min 5 (pos sdLst)
  let raw := if hasCombined then pos combinedOpt else pos muniLst + effSd
  let capped := min 52 raw
  if pos earned == 0 then 0
  else if capped > 10 && pos earned < 12000 then 0
  else capped

def paAct511CombinedBp (rawSdBp rawMuniBp act1Bp : Int) (homeRule : Bool) : Int × Int :=
  let effSdBase :=
    if homeRule then pos rawSdBp
    else if pos rawSdBp + pos rawMuniBp > 100 then min (pos rawSdBp) 50
    else pos rawSdBp
  let effMuni :=
    if homeRule then pos rawMuniBp
    else min (pos rawMuniBp) (pos (100 - effSdBase))
  (effSdBase + pos act1Bp, effMuni)

def paSchoolDistrictCharges (g : CanonGlobal) : List Charge :=
  if !(g.year == 2025 || g.year == 2026) || g.entity == .company then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "PA" then [] else
  let resState := (TaxKernel.K.«residentState».str h).trimAscii.toString.toUpper
  let stateRes := resState == "" || resState == "PA"
  let rawCity := (TaxKernel.K.«city».str h).trimAscii.toString
  let ck := normCityKey rawCity
  let isPhilaCity := ck == "philadelphia" || ck == "phila" || ck == "city of philadelphia"
  -- 1. Philadelphia School Income Tax on flat household inputs (when paPhilaBusinessAndSchoolTax object is absent)
  let philaSitCharges : List Charge :=
    if !isPhilaCity || TaxKernel.K.«paPhilaBusinessAndSchoolTax».hasEntry h then [] else
    let res := stateRes && TaxKernel.K.«cityResident».bool h (TaxKernel.K.«resident».bool h true)
    if !res then [] else
    let sitBase := pos g.household.dividends + pos (TaxKernel.K.«shortTermCapGains».int h) + pos (TaxKernel.K.«taxableUnearnedIncome».int h)
    if sitBase == 0 then [] else
    let due := paPhilaSitCalc g.year sitBase
    let rateStr := if g.year == 2025 then "3.74%" else "3.735%"
    [flatCharge .pit "Philadelphia school income tax" due (level := .local) (base := sitBase)
      (statute := s!"53 P.S. § 16101; Phila. Code § 19-1804 (Philadelphia School Income Tax, {rateStr} on resident unearned income); {g.year}")]
  -- 2. PA school district EIT, Act 511 combined cap, Act 1 additional rate, nonresident rule, and Local Services Tax
  let rawSd := (TaxKernel.K.«schoolDistrict».str h).trimAscii.toString
  let sdKey := normCityKey rawSd
  let isPgh := sdKey == "pittsburgh" || sdKey == "pittsburghsd"
    || sdKey == "pittsburgh school district" || sdKey == "school district of pittsburgh"
  let isPhilaSd := sdKey == "philadelphia" || sdKey == "philadelphiasd"
    || sdKey == "school district of philadelphia"
  let rawMuni := (TaxKernel.K.«municipality».str h).trimAscii.toString
  let rawWorkMuni := (TaxKernel.K.«workMunicipality».str h).trimAscii.toString
  let hasLstInput := isPgh || TaxKernel.K.«lstCombined».hasEntry h || TaxKernel.K.«lstMuni».hasEntry h || TaxKernel.K.«lstSd».hasEntry h
  let sdRes := stateRes && TaxKernel.K.«schoolDistrictResident».bool h (TaxKernel.K.«resident».bool h true)
  let base := householdEarnedBase g h "paSdEarnings" "paSourceEarnings" sdRes
  let eitCharges : List Charge :=
    if rawSd == "" && rawWorkMuni == "" then []
    else if !sdRes then
      -- 53 P.S. §§ 6924.301.1(f)(5), 6924.312: PA 2nd/3rd/4th class school districts cannot tax nonresidents;
      -- workplace nonresidents pay only municipal nonresident EIT.
      let muniName := if rawWorkMuni != "" then rawWorkMuni else rawMuni
      if muniName == "" || ck != "" then [] else
      let nonresBp := if TaxKernel.K.«muniNonresEitRateBp».hasEntry h then pos (TaxKernel.K.«muniNonresEitRateBp».int h) else 100
      let due := paMuniEitCalc base nonresBp
      [flatCharge .pit s!"Pennsylvania municipal nonresident earned income tax ({muniName})" due (level := .local) (base := base)
        (statute := s!"53 P.S. §§ 6924.301.1(f)(5), 6924.311(3), 6924.312 (nonresident exempt from PA school district EIT; municipal nonresident EIT {nonresBp} bp, {muniName}, PA); {g.year}")]
    else if rawSd == "" || isPhilaSd then []
    else if isPgh then
      -- 24 P.S. §§ 588.2, 6-652.1(a)(2): School District of Pittsburgh separate statutory 2.0% resident EIT.
      let sdBp := if TaxKernel.K.«sdEitRateBp».hasEntry h then pos (TaxKernel.K.«sdEitRateBp».int h) else 200
      let due := paMuniEitCalc base sdBp
      [flatCharge .pit s!"Pennsylvania school district earned income tax ({rawSd})" due (level := .local) (base := base)
        (statute := s!"24 P.S. §§ 588.2, 6-652.1(a)(2); 53 P.S. § 6924.311(3) (School District of Pittsburgh statutory resident EIT {sdBp} bp); {g.year}")]
    else
      let act1Bp := pos (TaxKernel.K.«act1SdEitRateBp».int h)
      let homeRule := TaxKernel.K.«homeRuleException».bool h false
      if rawMuni != "" && ck == "" then
        let rawSdBp := if TaxKernel.K.«sdEitRateBp».hasEntry h then pos (TaxKernel.K.«sdEitRateBp».int h) else 50
        let rawMuniBp := if TaxKernel.K.«muniEitRateBp».hasEntry h then pos (TaxKernel.K.«muniEitRateBp».int h) else 50
        let (effSdBp, effMuniBp) := paAct511CombinedBp rawSdBp rawMuniBp act1Bp homeRule
        let sdDue := paMuniEitCalc base effSdBp
        let muniDue := paMuniEitCalc base effMuniBp
        [flatCharge .pit s!"Pennsylvania school district earned income tax ({rawSd})" sdDue (level := .local) (base := base)
          (statute := s!"53 P.S. §§ 6924.301.1, 6924.311(3){if act1Bp > 0 then ", 6926.321, 6926.322" else ""} (PA Act 511 combined 1% cap / sharing split; SD {rawSd} {effSdBp} bp); {g.year}"),
         flatCharge .pit s!"Pennsylvania municipal earned income tax ({rawMuni})" muniDue (level := .local) (base := base)
          (statute := s!"53 P.S. § 6924.311(3) (PA Act 511 combined 1% cap / sharing split; municipality {rawMuni} {effMuniBp} bp); {g.year}")]
      else
        let baseSdBp := if TaxKernel.K.«sdEitRateBp».hasEntry h then pos (TaxKernel.K.«sdEitRateBp».int h) else 50
        let totalSdBp := baseSdBp + act1Bp
        let due := paMuniEitCalc base totalSdBp
        [flatCharge .pit s!"Pennsylvania school district earned income tax ({rawSd})" due (level := .local) (base := base)
          (statute := s!"53 P.S. §§ 6924.301.1, 6924.311(3){if act1Bp > 0 then "; 53 P.S. §§ 6926.321, 6926.322 (Act 1 voter-approved additional rate " ++ toString act1Bp ++ " bp)" else ""} (PA school district resident EIT, {rawSd}, {totalSdBp} bp); {g.year}")]
  let lstCharges : List Charge :=
    if !hasLstInput then [] else
    let muniLst := TaxKernel.K.«lstMuni».int h 47
    let sdLst := TaxKernel.K.«lstSd».int h 5
    let hasComb := TaxKernel.K.«lstCombined».hasEntry h
    let combOpt := TaxKernel.K.«lstCombined».int h
    let gf := TaxKernel.K.«lstSdGrandfathered».bool h false
    let lstDue := paLstCalc base muniLst sdLst combOpt hasComb gf
    let place := if rawMuni != "" then rawMuni else if rawSd != "" then rawSd else rawWorkMuni
    [flatCharge .other s!"Pennsylvania local services tax ({place})" lstDue (level := .local) (base := base)
      (statute := s!"53 P.S. §§ 6924.301.1(e)(1), 6924.311(8) (PA Local Services Tax, $52 combined cap, $5 SD cap unless grandfathered, mandatory $12,000 low-income exemption when combined > $10; {place}); {g.year}")]
  philaSitCharges ++ eitCharges ++ lstCharges

def paSchoolDistrictF : Family :=
  { name := "1155 Pennsylvania school district EIT, LST, and Philadelphia SIT (53 P.S. §§ 6924.301.1, 6924.311, 6924.312, 6926.321, 16101; 24 P.S. § 588.2)",
    covers := [],
    run := fun _ g _ => paSchoolDistrictCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard paPhilaSitCalc 2025 25000 == 935
#guard paPhilaSitCalc 2026 20000 == 747
#guard paMuniEitCalc 75000 200 == 1500
#guard paMuniEitCalc 90000 50 == 450
#guard paAct511CombinedBp 80 80 0 false == (50, 50)
#guard paAct511CombinedBp 50 50 45 false == (95, 50)
#guard paLstCalc 45000 47 5 0 false false == 52
#guard paLstCalc 45000 47 10 0 false false == 52
#guard paLstCalc 10500 47 5 0 false false == 0
#guard paLstCalc 10500 5 5 0 false false == 10

def families : List Family := [family, hotelFeeF, gaLocalSalesF, cookCountyPropertyF, miCityIncomeF, moEarningsTaxF, chicagoUseF, deMuniEventLodgingF, inMuniWheelF, txLocalPropertyF, orExtraF, wilmingtonDeEitF, paMuniEitF, ohMuniIncomeF, paSchoolDistrictF]

-- hand figures: single NYC TI 92,000 -> 1,813 + 3.876 % x 42,000 = 3,440
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nycTax "S" 92000 == 3440
#guard nycRateReduction "S" 92000 == 203
#guard nycTax "MFJ" 21600 == 665
#guard orFedSubLimit false false 132000 == 5100
#guard orFedSubLimit true false 285000 == 1700
#guard kySchoolCapBp true == 75
end UsGlobal.LocalTaxes
