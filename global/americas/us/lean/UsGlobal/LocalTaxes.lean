import UsGlobal.NyPit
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
  g.household.gross + pos (intField (hr g) "retirementIncome") + isum (g.incomes.map (·.amount))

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
  (["New York", "New York City", "NYC"] : List String).contains (strField h "city")
  || (strField h "city" == "" && (["Bronx", "Kings", "New York", "Queens", "Richmond"] : List String).contains (strField h "county"))

def nyStatus (g : CanonGlobal) : String :=
  let h := hr g
  let hh := g.household
  let mfs : Bool := strField h "filingStatus" == "MFS" || (hh.married && hh.adults.length < 2)
  if mfs then "MFS" else if hh.married then "MFJ" else if !hh.children.isEmpty then "HOH" else "S"

/-- NY taxable income as UsGlobal/NyPit.lean computes it (§ 614 standard deduction, § 616 dependent exemptions). -/
def nyTi (g : CanonGlobal) (status : String) (agi : Int) : Int :=
  let h := hr g
  let std : Int := if boolField h "claimedAsDependent" then 3100
    else if status == "MFJ" then 16050 else if status == "HOH" then 11200 else 8000
  pos (agi - std - 1000 * g.household.children.length)

def nycCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if !yearOk g || strField h "usState" != "NY" || !isNyc h then [] else
  if !boolField h "nycResident" (boolField h "nyResident" (boolField h "resident" true)) then [] else
  -- Tax Law § 1304-B / NYC Admin. Code § 11-1712: the city AGI is the state § 612 AGI, with IRA distributions (usbaws7)
  let agi := agiOf g + isum ((match h.getObjValD "adults" with | .arr a => a.toList | _ => []).map (fun a => pos (intField a "iraDistributions")))
  let status := nyStatus g
  let ti := nyTi g status agi
  let tax := nycTax status ti
  let dep := boolField h "claimedAsDependent"
  let nEx : Int := (if status == "MFJ" then 2 else 1) + g.household.children.length
  let hhc := if dep then 0 else min tax (nycHouseholdCredit status nEx agi)
  let fixed := if dep || agi > 250000 then 0 else (if status == "MFJ" then 125 else 63)
  let rr := if agi > 500000 then 0 else nycRateReduction status ti
  [charge .pit "New York City resident personal income tax" agi (fun _ => ti) (fun _ => tax)
    (credit := hhc + fixed + rr) (refundable := true) (level := .local)
    (statute := s!"NYC Admin. Code § 11-1701 / N.Y. Tax Law § 1304 (rates as published in IT-201-I 2025 and IT-2105-I 2026; {status}); NYC household credit (IT-201-I Tables 4-6); NYC school tax credit, fixed amount and rate reduction amount (Tax Law § 1310 (e), IT-201-I lines 69, 69a); {g.year}")]

def yonkersCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if !yearOk g || strField h "usState" != "NY" || strField h "city" != "Yonkers" then [] else
  if !boolField h "yonkersResident" (boolField h "nyResident" (boolField h "resident" true)) then [] else
  let agi := agiOf g
  let nys : Int := isum ((NyPit.charges g agi).filter (fun c => c.tax == "New York State personal income tax") |>.map (fun c => pos c.due))
  [charge .pit "Yonkers resident income tax surcharge" nys id (fun x => divR .down (x * 1675) 10000) (level := .local)
    (statute := s!"N.Y. Tax Law § 1321 (Yonkers resident income tax surcharge, 16.75 % of the net state tax as in the IT-201-I 2025 worksheet and IT-2105-I 2026 line 22a); nonresident earnings tax not modelled; {g.year}")]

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
  let fs := strField h "filingStatus"
  if fs == "MFS" || fs == "S" then false
  else fs == "MFJ" || fs == "HOH" || fs == "QSS" || boolField h "married" g.household.married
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
  let given := intField h "oregonTaxableIncome" (intField h "taxableIncome" (-1))
  if given ≥ 0 then given else
  let agi := agiOf g
  let mfs := strField h "filingStatus" == "MFS"
  let joint := orJoint g
  let std : Int := if mfs then 2835 else if strField h "filingStatus" == "HOH" || (!g.household.married && !g.household.children.isEmpty) then 4560
    else if joint then 5670 else 2835
  pos (agi - std - min (pos (intField h "federalIncomeTax")) (orFedSubLimit joint mfs agi))

def isMultnomah (h : Json) : Bool :=
  strField h "usState" == "OR" && (strField h "county" == "Multnomah" || strField h "county" == "Multnomah County")

def isMetro (h : Json) : Bool :=
  strField h "usState" == "OR" && (strField h "district" == "PortlandMetro" || strField h "district" == "Metro"
    || boolField h "metroDistrict" || boolField h "metroResident")

def multPfaCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if !yearOk g || !isMultnomah h then [] else
  let res := boolField h "multnomahResident" (boolField h "resident" true)
  let base := if res then orTaxableIncome g else pos (intField h "multnomahSourcedIncome")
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
  let res := boolField h "metroResident" (boolField h "resident" true)
  let base := if res then orTaxableIncome g else pos (intField h "metroSourcedIncome")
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
  let c := g.raw.getObjValD "company"
  let o := if hasK c "seattlePet" then c.getObjValD "seattlePet"
    else if strField c "city" == "Seattle" && hasK c "priorYearPayroll" then c else Json.null
  if o == Json.null then [] else
  let listed := match o.getObjValD "employees" with
    | .arr a => a.toList.map (fun j => match j with | .num n => numToInt n | _ => 0)
    | _ => []
  let emps := if listed.isEmpty && hasK o "employeeComp" then [intField o "employeeComp"] else listed
  let pay := intField o "seattlePayroll" (isum emps)
  let prior := intField o "priorYearPayroll"
  let y := g.year
  let tax := petTax y prior pay emps (intField o "groceryExemptSalesPct") (boolField o "preempted") (boolField o "nonprofitHealthcare")
  let (thr, lo, hi, _, _) := petParams y
  [flatCharge .payroll "Seattle payroll expense tax" tax (level := .local) (bearer := .entity) (base := pay)
    (statute := s!"SMC 5.38.030, 5.38.040, 5.38.045, 5.38.070; City of Seattle, WA, municipal; {y}; prior-year Seattle payroll threshold {thr}, employee compensation bands {lo}-{hi - 1} and {hi}+{if boolField o "nonprofitHealthcare" then "; non-profit healthcare deduction of the lower band (through 2026)" else ""}")]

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
  if g.entity == .company || !yearOk g || strField h "usState" != "OR" then [] else
  let res := boolField h "orResident" (boolField h "resident" true)
  let w0 := isum (g.household.adults.map (·.wages))
  let w := if w0 > 0 then w0 else pos (intField h "wages")
  let base := if res then w
    else if hasK h "orWages" then pos (intField h "orWages")
    else if strField h "workState" == "OR" then w else 0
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
  strField j "usState" == "OR" && (strField j "district" == "TriMet" || boolField j "trimetDistrict"
    || trimetZips.contains (strField j "zip") || trimetZips.contains (strField j "zipCode"))

def trimetRate : Int := 8237   -- per 1,000,000 (0.008237), 2025 and 2026

def trimetSe (nese : Int) : Int := divR .halfUp (pos (nese - 400) * trimetRate) 1000000

#guard trimetSe 120000 == 985
#guard trimetSe 400 == 0

def trimetCharges (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  if g.entity == .company then
    let c := g.raw.getObjValD "company"
    if !inTriMet c || boolField c "exemptEmployer" then [] else
    let w := pos (intField c "trimetPayroll" (intField c "payroll"))
    let tax := divR .halfUp (w * trimetRate) 1000000
    if tax == 0 then [] else
    [flatCharge .payroll "TriMet employer payroll tax" tax (level := .local) (bearer := .entity) (base := w)
      (statute := s!"TriMet Code 13.06, 13.09 (0.008237 of wages for services within the District); Tri-County Metropolitan Transportation District, Oregon; {g.year}")]
  else
    let h := hr g
    if !inTriMet h then [] else
    let share := intField h "trimetSeShare" 100
    let adults := g.household.adults
    let neses : List Int := if hasK h "netSelfEmploymentEarnings" && adults.length <= 1 then [pos (intField h "netSelfEmploymentEarnings")]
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
  (jarr (g.raw.getObjValD "consumption")).zipIdx.foldr (fun (s, i) acc =>
    if strField s "hotelCity" != "NYC" || !hasK s "nights" then acc else
    let n := pos (intField s "nights")
    let rooms := max 1 (intField s "rooms" 1)
    let units := max 1 (intField s "units" 1)
    if n == 0 || n >= 180 || boolField s "permanentResident" || boolField s "exemptOccupant" then acc else
    let rpd := pos (intField s "amount") / (n * rooms)
    let city := divR .halfUp (nycRoomDayCents rpd * rooms * n) 100
    let unit := divR .halfUp (150 * units * n) 100
    let ev := s!"consumption {i + 1}"
    (if city > 0 then [flatCharge .salesTax "Hotel room occupancy tax, per-room daily amount (New York City)" city (level := .local)
        (event := ev) (base := rooms * n) (statute := s!"N.Y.C. Admin. Code § 11-2502 (a) (rent ${rpd} per room per day: {nycRoomDayCents rpd} cents per room per day); City of New York; {g.year}")] else [])
    ++ [flatCharge .salesTax "Hotel unit fee (New York State, in New York City)" unit (level := .state) (event := ev) (base := units * n)
        (statute := s!"N.Y. Tax Law § 1104 ($1.50 per unit per day); State of New York, collected in New York City; {g.year}")]
    ++ acc) []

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
- KRS 160.621 (2025 text: archived capture 20250711173414 of id=3799, sha256 9a0dbf1869ad3f99...): "an excise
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
  if !yearOk g || strField h "usState" != "KY" then [] else
  if !boolField h "schoolDistrictResident" (boolField h "resident" true) then [] else
  let big := boolField h "kyCounty500k" (strField h "county" == "Jefferson")
  let olt : List Charge :=
    if !hasK h "kySchoolOltRateBp" then [] else
    let bp := min (kySchoolCapBp big) (pos (intField h "kySchoolOltRateBp"))
    let dflt := isum (g.household.adults.map (fun a => pos a.wages + pos a.selfEmployment))
    let base := pos ((if hasK h "kySchoolOltBase" then pos (intField h "kySchoolOltBase") else dflt) - pos (intField h "kySchoolOltExemptPay"))
    if bp == 0 then [] else
    [charge .pit "Kentucky school occupational license tax" base id (fun x => divR .halfUp (x * bp) 10000) (level := .local)
      (statute := s!"KRS 160.605 (compensation for work in the county and net profits {base}), 160.607 (1)-(2) rate {bp} bp (cap {kySchoolCapBp big} bp; district rate input), 160.611 residents only; {g.year}")]
  let sur : List Charge :=
    if g.year != 2025 || !hasK h "kySchoolSurtaxPct" || !hasK h "kyIncomeTaxLiability" then [] else
    let pct := min 20 (pos (intField h "kySchoolSurtaxPct"))
    let base := pos (intField h "kyIncomeTaxLiability")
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
    if strField h "usState" != "GA" || !hasK h "purchaseAmount" then [] else
    let amt := pos (intField h "purchaseAmount")
    if amt <= 0 then [] else
    let county := strField h "county"
    let city := strField h "city"
    let q := intField h "quarter" 1
    let qEff := if q >= 2 && q <= 4 then q else 1
    let locBp := if hasK h "localRateBp" then pos (intField h "localRateBp") else gaLocalRateBp26 county city qEff
    let stTax := divR .halfUp (amt * 400) 10000
    let locTax := divR .halfUp (amt * locBp) 10000
    [flatCharge .salesTax "Georgia state sales and use tax" stTax (level := .state) (base := amt)
      (statute := "O.C.G.A. § 48-8-30 (4% state sales and use tax); State of Georgia; 2026")]
    ++ (if locBp > 0 then
      [flatCharge .salesTax "Georgia local option sales and use tax" locTax (level := .local) (base := amt)
        (statute := s!"O.C.G.A. § 48-8-80 et seq. (GA DOR Q{qEff} 2026 general rate chart; {county}/{city} local {locBp} bp); 2026")]
      else [])
  let purchCharges : List Charge :=
    (jarr (g.raw.getObjValD "purchases")).zipIdx.foldr (fun (p, i) acc =>
      if strField p "salesTaxState" != "GA" || intField p "localRateBp" != 0 then acc else
      if strField p "exemption" != "" then acc else
      if !(hasK p "county" || hasK p "city") then acc else
      let amt := pos (intField p "price")
      if amt <= 0 then acc else
      let county := strField p "county"
      let city := strField p "city"
      let q := intField p "quarter" 1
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


/-- Cook County, IL Code §§ 74-63, 74-64 (Ord. 24-3623,
SHA256 c69badbe; Ord. 26-0936, eff. June 1, 2026,
SHA256 e0cbff39): assessment level percentages by Cook County real property class.
- Class 1 (§§ 74-63(1), 74-64(1)): unimproved real estate, 10%.
- Class 2 (§§ 74-63(2), 74-64(2)): residential <=6 units, farms, condos/co-ops, SROs, B&Bs, 10%.
- Class 3 (§§ 74-63(3), 74-64(3)): multi-family residential >6 units, 10%.
- Class 4 (§§ 74-63(4), 74-64(4)): non-residential not-for-profit, 20%.
- Class 5a / 5b (§§ 74-63(5)-(6), 74-64(5)-(6)): commercial / industrial, 25%.
- Class 6b (§§ 74-63(7), 74-64(7)): industrial incentive, 10% yrs 1-10 (and 10-yr renewals), 15% yr 11, 20% yr 12, 25% after.
- Class C (§§ 74-63(8), 74-64(8)): remediated property incentive, 10% yrs 1-10, 15% yr 11, 20% yr 12, 25% after.
- Class 7c (§§ 74-63(11), 74-64(11), Ord. 26-0936): 5-yr renewable commercial urban relief, 10% yrs 1-3, 15% yr 4, 20% yr 5, 25% after.
- Class 7d (§§ 74-63(12), 74-64(12), Ord. 26-0936): food-desert grocery store, 10% yrs 1-10 (one 12-yr renewal), 15% yr 11, 20% yr 12, 25% after.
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
  else if c == "6b" || c == "c" || c == "7d" then yr12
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
  if strField h "usState" != "IL" || (strField h "county").toLower != "cook" then [] else
  if !hasK h "propertyClass" || !hasK h "marketValue" then [] else
  let cls := strField h "propertyClass"
  let mv := pos (intField h "marketValue")
  let incYr := intField h "incentiveYear" 1
  let hasRehab := hasK h "rehabInvestment"
  let rehab := pos (intField h "rehabInvestment")
  let hasUnits := hasK h "units"
  let units := pos (intField h "units")
  let ownerOcc := boolField h "ownerOccupied"
  let pct := cookClassPct cls mv incYr rehab units hasRehab hasUnits ownerOcc
  if pct ≤ 0 || mv ≤ 0 then [] else
  let av := divR .halfUp (mv * pct) 100
  let eqBp := if hasK h "equalizerBp" then pos (intField h "equalizerBp") else 30300
  let eav := divR .halfUp (av * eqBp) 10000
  let ex := if boolField h "homestead" && cls.toLower == "2" then 10000 else 0
  let taxable := pos (eav - ex)
  let ratePer100k := if hasK h "taxRatePer100k" then pos (intField h "taxRatePer100k") else 6853
  let due := divR .halfUp (taxable * ratePer100k) 100000
  [flatCharge .propertyRecurrent s!"Cook County real property tax (class {cls})" due (level := .local) (base := taxable)
    (statute := s!"Cook County, IL Code §§ 74-63, 74-64 (Ord. 24-3623, Ord. 26-0936; class {cls} at {pct}% of market value {mv}, equalizer {eqBp}/10000, rate {ratePer100k}/100000); 35 ILCS 200/15-175; 2026")]

def cookCountyPropertyF : Family :=
  { name := "4105 Cook County real property tax classification (Cook County Code §§ 74-63, 74-64)",
    covers := [],
    run := fun _ g _ => cookCountyPropertyCharges g }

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
  if strField h "usState" != "MI" then [] else
  let cityStr := strField h "city"
  if cityStr == "" then [] else
  match miCityLookup cityStr with
  | none => []
  | some (disp, exAmt, prorate, resBp, nonresBp) =>
    let res := boolField h "cityResident" (boolField h "resident" true)
    let rateBp := if res then resBp else nonresBp
    let fs := (strField h "filingStatus").toUpper
    let isMfj := fs == "MFJ" || fs == "MARRIED_JOINT" || (fs == "" && g.household.married)
    let adultEarned := isum (g.household.adults.map (fun a => pos a.wages + pos a.selfEmployment))
    let earned := if adultEarned > 0 then adultEarned else pos (intField h "wages") + pos (intField h "selfEmployment")
    let unearned := pos g.household.interest + pos g.household.dividends + pos g.household.capitalGains + pos g.household.rentalIncome + isum (g.incomes.map (·.amount))
    let grossBase :=
      if hasK h "miCityIncome" then pos (intField h "miCityIncome")
      else if res then earned + unearned
      else if hasK h "miCitySourceIncome" then pos (intField h "miCitySourceIncome")
      else if hasK h "citySourceIncome" then pos (intField h "citySourceIncome")
      else earned
    let ded := pos (intField h "iraDeduction") + pos (intField h "employeeExpenses")
    let netBase := pos (grossBase - ded)
    let baseAdults : Int := if isMfj then 2 else 1
    let adultSeniors : Int := (g.household.adults.take (if isMfj then 2 else 1)).foldl (fun acc a => acc + (if a.age ≥ 65 then 1 else 0)) 0
    let topSenior : Int := if adultSeniors == 0 && intField h "age" ≥ 65 then 1 else 0
    let blindEx : Int := (if boolField h "blind" then 1 else 0) + (if isMfj && boolField h "spouseBlind" then 1 else 0)
    let depEx : Int := if !g.household.children.isEmpty then g.household.children.length else pos (intField h "dependents")
    let nEx : Int := baseAdults + adultSeniors + topSenior + blindEx + depEx
    let months := if hasK h "partYearMonths" then pos (intField h "partYearMonths") else 12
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
Official sources (all fetched 2026-12-04T18:23Z-18:24Z):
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
    let c := g.raw.getObjValD "company"
    if strField c "usState" != "MO" then [] else
    match moEarningsCity (strField c "city") with
    | none => []
    | some disp =>
      let base :=
        if hasK c "moCityNetProfits" then pos (intField c "moCityNetProfits")
        else if hasK c "netProfits" then pos (intField c "netProfits")
        else if hasK c "taxableIncome" then pos (intField c "taxableIncome")
        else if hasK c "profit" then pos (intField c "profit")
        else pos (intField c "netIncome")
      let due := moEarningsCalc base
      [flatCharge .cit s!"Missouri city earnings tax ({disp})" due (level := .local) (base := base)
        (statute := s!"RSMo §§ 92.111.1-.2, 92.115, 92.120, 92.150 (City of {disp}, MO; 1% municipal earnings tax on corporate net profits); {g.year}")]
  else
    let h := hr g
    if strField h "usState" != "MO" then [] else
    match moEarningsCity (strField h "city") with
    | none => []
    | some disp =>
      let res := boolField h "cityResident" (boolField h "resident" true)
      let adultEarned := isum (g.household.adults.map (fun a => pos a.wages + pos a.selfEmployment))
      let earned :=
        (if adultEarned > 0 then adultEarned else pos (intField h "wages") + pos (intField h "selfEmployment"))
        + pos (intField h "businessNetProfits")
      let base :=
        if hasK h "moCityEarnings" then pos (intField h "moCityEarnings")
        else if res then earned
        else if hasK h "moCitySourceEarnings" then pos (intField h "moCitySourceEarnings")
        else if hasK h "citySourceIncome" then pos (intField h "citySourceIncome")
        else if hasK h "cityWorkDays" && hasK h "totalWorkDays" && intField h "totalWorkDays" > 0 then
          let wd := min (pos (intField h "cityWorkDays")) (pos (intField h "totalWorkDays"))
          divR .halfUp (earned * wd) (pos (intField h "totalWorkDays"))
        else earned
      let due := moEarningsCalc base
      [flatCharge .pit s!"Missouri city earnings tax ({disp})" due (level := .local) (base := base)
        (statute := s!"RSMo §§ 92.111.1-.2, 92.115, 92.120, 92.150 (City of {disp}, MO; 1% municipal earnings tax, {if res then "resident wages and net profits" else "nonresident city-sourced wages and net profits"}); {g.year}")]

def moEarningsTaxF : Family :=
  { name := "1151 Missouri city earnings tax (RSMo §§ 92.111, 92.115, 92.120)",
    covers := [],
    run := fun _ g _ => moEarningsTaxCharges g }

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
  if strField h "usState" != "TX" then [] else
  match h.getObjVal? "txLocalProperty" with
  | .error _ | .ok .null => []
  | .ok cfg =>
    let defVal := pos (intField cfg "taxableValue")
    let units : List Json := match cfg.getObjValD "units" with | .arr a => a.toList | _ => []
    units.filterMap fun u =>
      let val := if hasK u "taxableValue" then pos (intField u "taxableValue") else defVal
      if val == 0 then none else
      let name := let s := strField u "name"; if s == "" then "Taxing unit" else s
      let kind := (strField u "kind").toLower
      let mo := pos (intField u "moRatePerM")
      let debt := pos (intField u "debtRatePerM")
      let proposed := if hasK u "adoptedRatePerM" then pos (intField u "adoptedRatePerM") else mo + debt
      let timely := boolField u "timelyAdopted" true
      let approved := boolField u "voterApproved" false
      let nnr := pos (intField u "nnrRatePerM")
      let prior := pos (intField u "priorYearRatePerM")
      let nnrMo := pos (intField u "nnrMoRatePerM")
      let unusedInc := pos (intField u "unusedIncrementPerM")
      let mcr := pos (intField u "mcrRatePerM")
      let priorEnrich := pos (intField u "priorEnrichmentPerM")
      let curDebt := if hasK u "currentDebtRatePerM" then pos (intField u "currentDebtRatePerM") else debt
      let hasVar := if kind == "isd" then hasK u "mcrRatePerM" else hasK u "nnrMoRatePerM"
      let effRate := txUnitEffRatePerM kind timely approved proposed curDebt nnr prior nnrMo unusedInc mcr priorEnrich hasVar
      let due := divR .halfUp (val * effRate) 1000000
      some (flatCharge .propertyRecurrent s!"Texas local property tax ({name})" due (level := .local) (base := val)
        (statute := s!"Tex. Tax Code §§ 26.04, 26.05{if kind == "isd" then ", 26.08(n)" else ""} ({name}, effective rate {effRate}/1000000 on taxable value ${val}); {g.year}"))

def txLocalPropertyF : Family :=
  { name := "4106 Texas overlapping local property tax rates (Tex. Tax Code §§ 26.04, 26.05)",
    covers := [],
    run := fun _ g _ => txLocalPropertyCharges g }

#guard txUnitEffRatePerM "general" true false 5500 1000 0 0 4000 100 0 0 true == 5240
#guard txUnitEffRatePerM "special" true false 1200 0 0 0 1000 0 0 0 true == 1080
#guard txUnitEffRatePerM "isd" true false 10000 2000 0 0 0 0 6800 400 true == 9300
#guard txUnitEffRatePerM "general" false false 5000 0 4200 4500 0 0 0 0 false == 4200

def families : List Family := [family, hotelFeeF, gaLocalSalesF, cookCountyPropertyF, miCityIncomeF, moEarningsTaxF, txLocalPropertyF]

-- hand figures: single NYC TI 92,000 -> 1,813 + 3.876 % x 42,000 = 3,440
#guard nycTax "S" 92000 == 3440
#guard nycRateReduction "S" 92000 == 203
#guard nycTax "MFJ" 21600 == 665
#guard orFedSubLimit false false 132000 == 5100
#guard orFedSubLimit true false 285000 == 1700
#guard kySchoolCapBp true == 75
end UsGlobal.LocalTaxes
