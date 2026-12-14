import AuGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead
import AuGlobal.FamilyIds

/-!
# Australia: optional statutory inputs (absent by default)

Every rule below reads keys that no earlier input line carries; a line without them computes exactly as before (the
family books no charge and the wrapped families run unchanged). Income year 2024-25 for the 2025 key, 2025-26 for the
2026 key. Amounts in AUD.

**Income tax of individuals (stacked on the 1.x income tax: the 1.x tax with the amounts less the 1.x tax without)**
* ITAA 1997 s. 8-1: outgoings incurred in gaining assessable income are deductible, not those of a private or domestic
  nature (s. 8-1 (2) (b)). `incomes[]` kind `interestExpense` (`purpose`: `investment`, `rental`, `private`).
* s. 26-31: travel relating to the use of residential premises as residential accommodation is not deductible;
  s. 40-27: no decline in value for previously used depreciating assets in residential premises; s. 26-102: holding
  costs of vacant land. `incomes[]` kind `rentalExpense` (`sort`: `travel`, `usedPlant`, `vacantLand`, `other`).
* Div 394, s. 394-10 (1): an amount paid under a forestry managed investment scheme is deductible in the income year
  paid, if the scheme's direct forestry expenditure is at least 70 % of its payments (`dfeBp`) and the trees are
  established within 18 months after the end of that year (`establishedWithinMonths`). `incomes[]` kind
  `forestryScheme`.
* ITAA 1936 ss. 82KZL-82KZMD: prepaid expenditure. Excluded expenditure (under $1,000) and, for an individual not
  carrying on a business, a prepayment whose eligible service period is at most 12 months and ends by the end of the
  next income year (s. 82KZM (1)), are deducted when incurred; a tax shelter arrangement (s. 82KZME) and longer
  periods are apportioned over the eligible service period (s. 82KZMD, at most 10 years). `incomes[]` kind
  `prepaidExpense` (`serviceMonths`, `monthsInYear`, `taxShelter`).
* Div 30, s. 30-15 items 1 and 5: a gift of property bought within 12 months is deductible at the lesser of its market
  value and the amount paid; property valued over $5,000 at its market value (s. 30-212: the Commissioner's
  valuation). `incomes[]` kind `giftOfProperty` (`marketValue`, `cost`, `heldMonths`).
* ITAA 1936 Div 7A: a loan by a private company to a shareholder or associate not repaid by the company's lodgment day
  is a dividend (s. 109D (1)), unfranked (s. 202-45 (g)), up to the distributable surplus (s. 109Y); not a loan made
  under a written agreement at the benchmark rate within the maximum term (s. 109N), except a minimum yearly repayment
  shortfall (s. 109E). `incomes[]` kind `privateCompanyLoan` (`complying`, `repaidBeforeLodgment`,
  `repaymentShortfall`, `distributableSurplus`).
* ITAA 1997 s. 207-145 (1) (a) and ITAA 1936 former s. 160APHO: no franking credit and no gross-up for a person who
  did not hold the shares at risk for 45 days (s. 160APHT: unless the person's franking credits in the year are at
  most $5,000); s. 207-157: none for a dividend received through dividend washing. `incomes[]` kind `frankedDividend`
  (`heldDays`, `washed`; franked at the 1.x franking rate).
**Fringe benefits tax** (FBTAA 1986; FBT year to 31 March; FBT Act 1986 rate 47 %; s. 5B gross-up: type 1 2.0802,
type 2 1.8868): benefits taken instead of salary are not assessable income of the employee (ITAA 1936 s. 23L).
Adult keys: `packagedBenefits`, `packagedBenefitsGst`, `mealEntertainment`, `mealEntertainmentGst`
(GST-credit entitlement, default true), `employerKind` (`pbi`: s. 57A (1), cap
$30,000 grossed up; `hospital`: s. 57A (2)-(3), cap $17,000; s. 5B (1E): salary-packaged meal entertainment has its
own $5,000 cap), `carBaseValue`, `carDays`, `carZeroEmission` (s. 8A: zero or low emissions car under the
fuel-efficient luxury car tax threshold), `carEmployeeContribution`; car statutory formula s. 9 (20 %);
living-away-from-home allowance (ss. 30-31): `lafhaAllowance`, `lafhaExempt` (exempt accommodation and food
components), `lafhaEligible` (ss. 31/31A valuation conditions). `lafhaAllowance` denotes the qualifying
s. 30 fringe benefit. It is excluded from employee assessable income by ITAA 1936 s. 23L in both cases;
without the valuation concession, s. 31B taxes its full value to the employer.
**Superannuation fund earnings**: ITRA 1986 s. 26 (1): 15 % on a complying fund's taxable income, 45 % on its
non-arm's length component (ITAA 1997 s. 295-550); earnings on retirement-phase assets are exempt current pension
income (Subdiv 295-F) within the transfer balance cap (Div 294: $1.9 m in 2024-25, $2 m from 1 July 2025).
`incomes[]` kind `superFundEarnings` (`balance`, `pensionPhase`, `nonArmsLength`).
**Minors** (ITAA 1936 Div 6AA, s. 102AC; ITRA 1986 Sch 11): eligible income of a person under 18: nil to $416, 66 %
of the excess to $1,307, then 45 % of the whole; excepted trust income (s. 102AG (2) (c) (i): from a trust created by
will) is taxed at ordinary rates. Child keys `unearnedIncome`, `exceptedTrustIncome`.
**Early stage investors** (ITAA 1997 Subdiv 360-A): non-refundable offset of 20 % of the amount paid for new shares
in a qualifying early stage innovation company (s. 360-25), at most $200,000 a year; none for an investor who is not
a sophisticated investor and invests more than $50,000 in the year (s. 360-20). `incomes[]` kind `esicInvestment`.
**Small business CGT concessions** (Div 152): basic conditions s. 152-10 (CGT small business entity, aggregated
turnover under $2 m, or net asset value at most $6 m, s. 152-15; active asset, s. 152-35); 15-year exemption
(s. 152-105: held 15 years, owner 55 or over and retiring): the gain is disregarded; otherwise the 50 % active asset
reduction (s. 152-205) after the discount, then the retirement exemption (s. 152-305) up to the $500,000 lifetime
limit (s. 152-320). Disposal keys `activeAsset`, `aggregatedTurnover`, `netAssetValue`, `ownerAge`, `retiring`,
`retirementExemption`. **Pre-CGT assets**: s. 104-10 (5) (a): a gain on an asset acquired before 20 September 1985 is
disregarded (disposal key `acquiredDate`).
**Companies**: R&D tax incentive (Div 355, s. 355-100): notional deductions of at least $20,000 (`rdExpenditure`)
give an offset at the company's tax rate plus 18.5 points (aggregated turnover under $20 m, refundable), otherwise plus
8.5 points up to 2 % R&D intensity and 16.5 points above (non-refundable); the expenditure is not also deducted
(s. 355-715). Long-term contracts: annual derived profit remains assessable (ss. 6-5, 8-1);
`contractProfitOnCompletion` supplies additional derived profit not already included in the company input. Petroleum resource rent tax
(PRRT Act 1987 s. 4: 40 %; PRRTAA 1987: assessable receipts less deductible expenditure and undeducted expenditure
carried forward with its uplift; from 1 July 2023 deductions of an LNG project at most 90 % of its assessable
receipts): `prrtReceipts`, `prrtExpenditure`, `prrtCarried`, `prrtUpliftBp`, flag `lngProject`; PRRT is deductible
for income tax (ITAA 1997 s. 40-750). Wine equalisation tax (A New Tax System (Wine Equalisation Tax) Act 1999: 29 %
of the wholesale value; producer rebate s. 19-15 up to $350,000 a year, shared by associated producers s. 19-20):
`wineWholesaleValue`, `wineRebateShareBp`. GST: margin scheme (GST Act Div 75, s. 75-10: GST is 1/11 of the margin)
on `sales[]` with `marginScheme`, `acquisitionPrice`; supply of a going concern GST-free (s. 38-325, `goingConcern`);
second-hand goods bought from an unregistered seller give an input tax credit of 1/11 of the consideration (Div 66,
s. 66-10; `inputs[]` with `secondHandFromUnregistered`).
-/

namespace AuGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def jArr (j : Json) (k : String) : List Json := (arrField j k).toList
def has (j : Json) (k : String) : Bool := match j.getObjVal? k with | .ok _ => true | _ => false
def coRaw (g : CanonGlobal) : Json := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null
def hhRaw (g : CanonGlobal) : Json := g.household.raw
def incomesOf (g : CanonGlobal) (k : String) : List Json := (jArr g.raw "incomes").filter (strField · "kind" == k)
def sumI (l : List Json) (f : Json → Int) : Int := l.foldl (fun a x => a + f x) 0
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000
/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company; `lawDate` is its alias -/
def lawDate (g : CanonGlobal) : String :=
  TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) (TaxKernel.K.«lawDate».str g.raw "9999-12-31")))

def bumpAdult (h : Json) (i : Nat) (k : String) (d : Int) : Json :=
  if d == 0 then h else
  let as := TaxKernel.K.«adults».arr h
  if i < as.size then h.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! k (toJson (intField a k + d))))
  else h

def pitTax (pit : List String → Json → Json) (args : List String) (h : Json) : Int := jsonIncomeTax (pit args h)

/-- year parameters: (transfer balance cap, fuel-efficient LCT threshold) -/
def tbc (yr : Nat) : Int := if yr ≥ 2026 then 2000000 else 1900000
def lctFuelEfficient (yr : Nat) : Int := if yr ≥ 2026 then 91387 else 89332

/-! ## Deductions and inclusions of a person (amount added to taxable income; negative = deduction) -/

def forestryDed (j : Json) : Int :=
  if TaxKernel.K.«dfeBp».int j 7000 ≥ 7000 && TaxKernel.K.«establishedWithinMonths».int j 18 ≤ 18 then pos (TaxKernel.K.«amount».int j) else 0

def prepaidDed (j : Json) : Int :=
  let a := pos (TaxKernel.K.«amount».int j)
  let n := max 1 (min 120 (TaxKernel.K.«serviceMonths».int j 12))
  let m := max 0 (min n (TaxKernel.K.«monthsInYear».int j n))
  if a < 1000 then a
  else if !(TaxKernel.K.«taxShelter».bool j) && n ≤ 12 then a
  else a * m / n

/-- ITAA1997s8-1(1)(a): "incurred in gaining or producing your assessable income";
(2)(b): no outgoing "of a private or domestic nature". Both2025/2026.
Investment/rental declares the qualifying portion and other s8-1 exclusions;
an explicit unsupported purpose supplies no income-producing classification.
An absent purpose retains the existing investment-record convention. -/
def interestDed (j : Json) : Int :=
  let purpose := if TaxKernel.K.«purpose».hasEntry j then TaxKernel.K.«purpose».str j else "investment"
  if purpose == "investment" || purpose == "rental" then pos (TaxKernel.K.«amount».int j) else 0

/-- s. 26-31 and s. 40-27 apply from 1 July 2017, s. 26-102 from 1 July 2019 (line key `lawDate`: an earlier date applies
the rule in force then, under which these outgoings were deductible under s. 8-1 and Div 40). -/
def rentalDed (ld : String) (j : Json) : Int :=
  let s := TaxKernel.K.«sort».str j "other"
  if ((s == "travel" || s == "usedPlant") && ld ≥ "2017-07-01") || (s == "vacantLand" && ld ≥ "2019-07-01") then 0 else pos (TaxKernel.K.«amount».int j)

def giftDed (j : Json) : Int :=
  let mv := pos (TaxKernel.K.«marketValue».int j (TaxKernel.K.«amount».int j))
  let c := pos (TaxKernel.K.«cost».int j mv)
  if TaxKernel.K.«heldMonths».nat j 12 < 12 then min mv c else mv

def div7a (j : Json) : Int :=
  let a := pos (TaxKernel.K.«amount».int j)
  let net := if TaxKernel.K.«complying».bool j then pos (TaxKernel.K.«repaymentShortfall».int j) else pos (a - TaxKernel.K.«repaidBeforeLodgment».int j)
  if TaxKernel.K.«distributableSurplus».hasEntry j then min net (pos (TaxKernel.K.«distributableSurplus».int j)) else net

/-- franked dividends: (with the credit, without) per item -/
def frankAllowed (g : CanonGlobal) (p : Nat) (j : Json) : Bool :=
  let mine := (incomesOf g "frankedDividend").filter (natField · "person" == p)
  let credits := sumI mine (fun x => mulBp (pos (TaxKernel.K.«amount».int x)) 4286)
  -- ITAA1997s207-157(4): individual annual offset sum "$5000 or less";
  -- (5): disregard this Subdivision for this individual, retain its application
  -- to an entity through which a distribution flows indirectly. Both2025/2026.
  -- Qualified declaration includes the complete statutory annual sum and other
  -- distribution-credit conditions; the sum cannot contradict known direct credits.
  let a := (TaxKernel.K.«adults».arr (hhRaw g)).getD p Json.null
  let annual := match a.getObjVal? TaxKernel.K.«distributionOffsetAnnualSumCents».name with
    | .ok (.num _) => TaxKernel.K.«distributionOffsetAnnualSumCents».int a (-1)
    | _ => -1
  let potential := sumI mine (fun x => pos (TaxKernel.K.«amount».int x))
  let h := bumpAdult (hhRaw g) p "dividends" potential
  let person := (_root_.parseHousehold h false false).persons.getD p {}
  let known := AuTax.personFrankingCreditC person
  let small := (g.year == 2025 || g.year == 2026) &&
    TaxKernel.K.«distributionOffsetAnnualSumQualified».bool a && 0 ≤ annual && annual ≤ 500000 && known ≤ annual
  -- ITAA1997s207-145(1)(a)/(e)/(f): "not a qualified person" means the
  -- credit "is not included in the assessable income" and "not entitled to a tax offset".
  -- This record's declared complete qualification failure overrides other gates;
  -- no at-risk/related-payment status is inferred from holding days alone. Bothkeys.
  let personEligible := !((g.year == 2025 || g.year == 2026) && TaxKernel.K.«frankingPersonIneligible».bool j)
  personEligible && (!(TaxKernel.K.«washed».bool j) || lawDate g < "2013-07-01" || small) &&
    (TaxKernel.K.«dividendHoldingDays».nat j (TaxKernel.K.«heldDays».nat j 45) ≥ 45 || credits ≤ 5000)

def personItems (g : CanonGlobal) (k : String) (p : Nat) : List Json := (incomesOf g k).filter (natField · "person" == p)

/-- (selfEmployment change, wages change, dividends change) of person p -/
def personAdj (g : CanonGlobal) (p : Nat) : Int × Int × Int :=
  let ded := sumI (personItems g "interestExpense" p) interestDed + sumI (personItems g "rentalExpense" p) (rentalDed (lawDate g))
    + sumI (personItems g "forestryScheme" p) forestryDed + sumI (personItems g "prepaidExpense" p) prepaidDed
    + sumI (personItems g "giftOfProperty" p) giftDed
  -- ITAA 1997 s. 6-5: interest is ordinary income, assessable in full (an `incomes` record of kind interest), at the
  -- 1.x scale like the other inclusions here
  let inc := sumI (personItems g "privateCompanyLoan" p) div7a + sumI (personItems g "interest" p) (fun x => TaxKernel.K.«amount».int x)
  let fr := personItems g "frankedDividend" p
  let frOk := sumI (fr.filter (frankAllowed g p)) (fun x => pos (TaxKernel.K.«amount».int x))
  let frNo := sumI (fr.filter (fun x => !(frankAllowed g p x))) (fun x => pos (TaxKernel.K.«amount».int x))
  -- ITAA 1936 s. 23L(1): a s. 30 living-away fringe benefit is not employee assessable income,
  -- including when the FBTAA s. 31B full-value rule applies (no valuation concession).
  -- ITAA 1997 s. 328-365 (1) (a) (GFL 30 Nov 2026): net small business income is assessable income "to the extent
  -- that it relates to the entity carrying on a business": a Division 7A dividend, interest and a dividend whose
  -- franking is not allowed are not, so they enter as wages (income tax and Medicare levy, no small business income
  -- tax offset of s. 328-355), not as self-employment income; the deductions stay against self-employment
  (0 - ded, inc + frNo, frOk)

def nAdults (g : CanonGlobal) : Nat := (TaxKernel.K.«adults».arr (hhRaw g)).size

def adjustedHousehold (g : CanonGlobal) : Json :=
  (List.range (nAdults g)).foldl (fun h p =>
    let (se, w, d) := personAdj g p
    bumpAdult (bumpAdult (bumpAdult h p "selfEmployment" se) p "wages" w) p "dividends" d) (hhRaw g)

def pitKinds : List String :=
  ["interestExpense", "rentalExpense", "forestryScheme", "prepaidExpense", "giftOfProperty", "privateCompanyLoan",
   "frankedDividend", "interest"]

def anyPit (g : CanonGlobal) : Bool :=
  pitKinds.any (fun k => !(incomesOf g k).isEmpty) || (TaxKernel.K.«adults».arr (hhRaw g)).toList.any (has · "lafhaAllowance")

def pitStatute : String :=
  "ITAA 1997 s. 8-1, s. 26-31, s. 26-102, s. 40-27, s. 394-10, s. 30-15, s. 207-145, s. 207-157; ITAA 1936 ss. 82KZL-82KZMD, ss. 109D, 109E, 109N, 109Y, s. 160APHO, s. 160APHT; ITAA 1936 s. 23L(1), FBTAA 1986 s. 30 (qualified fringe benefit excluded from employee assessable income; ss. 31-31B govern employer valuation); rates: ITRA 1986 (1.x model)"

/-! ## Fringe benefits tax -/

def fbtRate : Int := 4700
/-- grossed-up value, type 1 (2.0802) and type 2 (1.8868), FBTAA s. 5B -/
def gross1 (x : Int) : Int := (x * 20802 + 5000) / 10000
def gross2 (x : Int) : Int := (x * 18868 + 5000) / 10000

def carValue (yr : Nat) (a : Json) : Int :=
  let bv := pos (TaxKernel.K.«carBaseValue».int a)
  if bv == 0 then 0 else
  if TaxKernel.K.«carZeroEmission».bool a && bv ≤ lctFuelEfficient yr then 0 else
  let days := max 0 (min 365 (TaxKernel.K.«carDays».int a 365))
  pos (bv * 2000 * days / (10000 * 365) - TaxKernel.K.«carEmployeeContribution».int a)

/-- FBTAA 1986 s. 30(1): the qualifying allowance "constitutes a benefit provided by the employer".
Under ss. 31/31A, reduce the value by the exempt accommodation and food components;
otherwise s. 31B(2): "the taxable value ... is the amount of the fringe benefit".
`lafhaAllowance` represents the s. 30 amount; `lafhaEligible` flags the valuation
conditions, including the required declarations, rather than employee tax status.
ITAA 1936 s. 23L(1): "is not assessable income and is not exempt income".
Official copies covering 2025 and 2026:
https://www.legislation.gov.au/C2004A03280/2025-01-01/2025-01-01/text/original/epub/OEBPS/document_1/document_1.html
SHA256 38f56f0aba8a6ab90eddf0172ed6f303625dd3634120f821efd51c26d52d6789;
https://www.legislation.gov.au/C1936A00027/2025-01-01/2025-01-01/text/original/epub/OEBPS/document_1/document_1.html
SHA256 0345c6c519e4c12b921abd950527110f4fba182fe6c4bd733e4a98fd0c0d30be.
2026-07-01 copies and hashes: jobs/ownau/law_fetches.md. -/
def lafhaValue (a : Json) : Int :=
  let amount := pos (TaxKernel.K.«lafhaAllowance».int a)
  let exempt := if TaxKernel.K.«lafhaEligible».bool a then min amount (pos (TaxKernel.K.«lafhaExempt».int a)) else 0
  amount - exempt

/-- FBTAA5C(3)-(4),149A: type 1 requires entitlement to an input tax credit;
otherwise the expense benefit belongs to type 2 under5B(1C). The declared flag
covers the provider and its GST group. Existing meal input defaults to creditable.
Official2025/2026 text, URLs and hashes: ownaub/report.md X-7aad5a1f. -/
def mealHasGstCredit (yr : Nat) (a : Json) : Bool :=
  if yr == 2025 || yr == 2026 then TaxKernel.K.«mealEntertainmentGst».bool a true else true

/-- (grossed-up taxable amount, statute) of adult a's benefits -/
def fbtOf (yr : Nat) (a : Json) : Int :=
  let pk := pos (TaxKernel.K.«packagedBenefits».int a)
  let t1 := (if TaxKernel.K.«packagedBenefitsGst».bool a then pk else 0) + carValue yr a
  let t2 := (if TaxKernel.K.«packagedBenefitsGst».bool a then 0 else pk)
    + lafhaValue a
  let main := gross1 t1 + gross2 t2
  let mealValue := pos (TaxKernel.K.«mealEntertainment».int a)
  let meal := if mealHasGstCredit yr a then gross1 mealValue else gross2 mealValue
  match TaxKernel.K.«employerKind».str a "other" with
  -- FBTAA1986s.5B(1E) steps1-4: combine grossed-up benefits, then step2
  -- "subtract $17,000" for a qualifying hospital employee; step3 "$30,000"
  -- otherwise; step4 reduce positive excess by the "lesser of ... $5,000"
  -- and the salary-packaged meal/facility component. Its GST-credit entitlement
  -- is declared by mealEntertainmentGst; actual-value annual employee share
  -- under s.5B(1M) is supplied by the existing amount input.
  -- EmployerKind denotes established s.57A qualification (endorsed PBI or
  -- eligible public/other hospital employment), not any private hospital.
  -- Official FBTAA1986versions2025-01-01/2026-07-01, same rule bothyearkeys;
  -- hashes38f56f0aba8a6ab90eddf0172ed6f303625dd3634120f821efd51c26d52d6789 /
  -- 50e1e1340d0831c722af4282c3e9b1889a1621698456c861e3ced0afa76e0707.
  | "pbi" => pos (main + meal - 30000 - min meal 5000)
  | "hospital" => pos (main + meal - 17000 - min meal 5000)
  | _ => main + meal

def fbtKeys : List String :=
  ["packagedBenefits", "mealEntertainment", "carBaseValue", "lafhaAllowance"]

/-- FBTAA s.5B(1C): type 2 aggregate / (1 - FBT rate); FBTAct s.6: "is 47%".
For an ordinary employer with only type 2 benefits, retain 47/53 until final whole-AUD rounding.
ss.23,31B supply the declared taxable values; no GST-creditable benefit or s.57A cap here.
Same 2025/2026 text; official URLs, versions and hashes in ownaub/report.md. -/
def ordinaryType2Value (yr : Nat) (a : Json) : Option Int :=
  let pk := pos (TaxKernel.K.«packagedBenefits».int a)
  let meal := pos (TaxKernel.K.«mealEntertainment».int a)
  let t1 := (if TaxKernel.K.«packagedBenefitsGst».bool a then pk else 0) + carValue yr a
    + (if mealHasGstCredit yr a then meal else 0)
  let ordinary := TaxKernel.K.«employerKind».str a "other" == "other"
  if ordinary && t1 == 0 then
    -- FBTAA5C(4),5B(1C),23: include the non-creditable external reimbursement.
    some ((if TaxKernel.K.«packagedBenefitsGst».bool a then 0 else pk) + lafhaValue a
      + (if mealHasGstCredit yr a then 0 else meal))
  else none

def fbtCharges (yr : Nat) (g : CanonGlobal) : List Charge :=
  ((TaxKernel.K.«adults».arr (hhRaw g)).toList.zipIdx.filter (fun (a, _) => fbtKeys.any (has a ·))).map fun (a, i) =>
    let (base, due) := match ordinaryType2Value yr a with
      | some v => (v, divR .halfUp (v * 47) 53)
      | none => let b := fbtOf yr a; (b, mulBp b fbtRate)
    charge .pit s!"Fringe benefits tax (employee {i + 1})" base id (fun _ => due) (bearer := .employer)
      (statute := "FBTAA 1986 ss. 5B(1C), 8A, 9, 23, 30-31F, 57A; Fringe Benefits Tax Act 1986 s. 6 (47 %); ITAA 1936 s. 23L")

/-! ## Superannuation fund earnings -/

def superTax (yr : Nat) (j : Json) : Int :=
  let e := TaxKernel.K.«amount».int j
  if TaxKernel.K.«nonArmsLength».bool j then mulBp (pos e) 4500 else
  let b := pos (TaxKernel.K.«balance».int j)
  let exempt := if TaxKernel.K.«pensionPhase».bool j then (if b == 0 then e else e * min b (tbc yr) / b) else 0
  mulBp (pos (e - exempt)) 1500

def superCharges (yr : Nat) (g : CanonGlobal) : List Charge :=
  (incomesOf g "superFundEarnings").zipIdx.map fun (j, i) =>
    flatCharge .pit s!"Income tax of a complying superannuation fund (earnings {i + 1})" (superTax yr j)
      (base := TaxKernel.K.«amount».int j)
      (statute := "ITRA 1986 s. 26 (1) (15 %; 45 % non-arm's length component, ITAA 1997 s. 295-550); exempt current pension income, ITAA 1997 Subdiv 295-F, within the transfer balance cap (Div 294)")

/-! ## Minors (Div 6AA) -/

def div6aa (u : Int) : Int := if u ≤ 416 then 0 else if u ≤ 1307 then mulBp (u - 416) 6600 else mulBp u 4500

/-- ITRA1986s15(2), Sch11PartIIcl1/2; keys2025/2026. Ordinary PartII
Sch7 rates30/37/45% at135000/190000; eligible45% subject to s15(2)cap.
"second resident personal tax rate" times416 plus "66%" excess, or ordinary
marginal tax, "whichever is the greater". s15(8) phaseout formula roundeddown:
416*(66-30)/(66-45)=713dollars. Amount returned in cents. -/
def minorNonResidentTaxC (ordinary eligible : Int) : Int :=
  let ordinary := pos ordinary
  let eligible := pos eligible
  let tax := fun n : Int =>
    min (pos n) 135000 * 30 + min (pos (n - 135000)) 55000 * 37 + pos (n - 190000) * 45
  let marginal := pos (tax (ordinary + eligible) - tax ordinary)
  let gross := eligible * 45
  let limited := if eligible ≤ 416 then min gross (max (eligible * 30) marginal)
    else if eligible ≤ 713 then min gross (max (416 * 30 + (eligible - 416) * 66) marginal)
    else gross
  tax ordinary + limited

def childCharges (pit : List String → Json → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  ((TaxKernel.K.«children».arr (hhRaw g)).toList.zipIdx.filter (fun (c, _) => TaxKernel.K.«unearnedIncome».hasEntry c || TaxKernel.K.«exceptedTrustIncome».hasEntry c || TaxKernel.K.«interest».hasEntry c || TaxKernel.K.«dividends».hasEntry c)).map
    fun (c, i) =>
      let ex := pos (TaxKernel.K.«exceptedTrustIncome».int c)
      let one := Json.mkObj [("id", "child"), ("adults", Json.arr #[Json.mkObj [("age", toJson (TaxKernel.K.«age».int c 10)), ("selfEmployment", toJson ex)]]), ("children", Json.arr #[])]
      let ord := if ex == 0 then 0 else pitTax pit args one
      -- ITAA1936s102AC/AD/AG; ITRA1986s13(2): "whichever is the greater";
      -- ITAA1997s61-115(2) caps LITO to non-eligible liability, both2025/2026.
      -- Qualified annual ordinary resident case; exceptedTrustIncome and unearnedIncome
      -- are net statutory components. The ordinary-assessment declaration includes
      -- s102AG(2)(a)(i)/(2AA) estate-derived property/accumulations, with (3)/(4)
      -- restrictions already applied to exceptedTrustIncome; no inference from
      -- trust formation alone. Employment income has a separate owner path.
      -- model review (2 Dec 2026): ITAA 1936 s. 102AC (1): a person under 18 at the end of the income year IS a prescribed
      -- person unless an excepted person (s. 102AC (2)), so the annual assessment (Sch 11 rates on the eligible income,
      -- Medicare Levy Act 1986 ss. 6-7 on the whole taxable income) is the default and needs no declaration; before,
      -- an undeclared minor paid 45 % with no Medicare levy (2 % less than the parent on the same income).
      let qualified := (g.year == 2025 || g.year == 2026) &&
        TaxKernel.K.«age».int c 10 < 18 && c.getObjValD TaxKernel.K.«taxResident».name != Json.bool false &&
        TaxKernel.K.«childEarnings».int c == 0 && TaxKernel.K.«wages».int c == 0
      -- nonResidentMinorOrdinary additionally declares complete full-year ordinary
      -- Australian taxable components (no treaty-exempt/foreign-source element,
      -- working-holiday or special assessment), and ITAA1936ss251T(a)/251U(1)(d)
      -- full-year prescribed Medicare status with dependant conditions supplied.
      let qualifiedNR := (g.year == 2025 || g.year == 2026) &&
        TaxKernel.K.«prescribedMinor».bool c && TaxKernel.K.«minorOrdinaryAssessment».bool c &&
        TaxKernel.K.«nonResidentMinorOrdinary».bool c && c.getObjValD TaxKernel.K.«taxResident».name == Json.bool false &&
        -- ITAA1997s61-110(1)(a): "resident at any time during the income year";
        -- a positive anytime/payment status contradicts this full-year NR assessment.
        !TaxKernel.K.«residentDuringIncomeYear».bool c && !TaxKernel.K.«frankingResidentAtPayment».bool c &&
        TaxKernel.K.«age».int c 10 < 18 && TaxKernel.K.«childEarnings».int c == 0 && TaxKernel.K.«wages».int c == 0
      -- ITAA 1936 s. 102AE (1): eligible assessable income is all the minor's assessable income that is not excepted
      -- (s. 102AE (2)): the child's own `interest` and `dividends` are read as such (model review, 2 Dec 2026).
      let u := pos (TaxKernel.K.«unearnedIncome».int c) + pos (TaxKernel.K.«interest».int c) + pos (TaxKernel.K.«dividends».int c)
      let annual := Json.mkObj [("id", "child"), ("year", toJson g.year),
        ("adults", Json.arr #[Json.mkObj [("age", toJson (TaxKernel.K.«age».int c 10)),
          ("selfEmployment", toJson ex), ("interest", toJson u),
          ("prescribedMinor", Json.bool true), ("minorOrdinaryAssessment", Json.bool true),
          ("eligibleTaxableIncome", toJson u)]]), ("children", Json.arr #[])]
      flatCharge .pit s!"Income tax of a minor (child {i + 1})"
        (if qualifiedNR then (minorNonResidentTaxC ex u + 50) / 100
          else if qualified then pitTax pit args annual else ord + div6aa u)
        (statute := if qualifiedNR then
          "ITRA1986s15(2)/(8),Sch11PartIIcl1/2: qualifiedordinarynonresidentminor; ITAA1997s61-110(1)(a)noLITO; ITAA1936ss251T(a)/251U(1)(d)qualifiedfullyearprescribedMedicarestatus"
          else if qualified then
          "ITAA1936ss102AC/102AD/102AG: qualified net components; ITRA1986s13/Sch11PartI annual ordinary/eligible assessment; ITAA1997s61-115(2) LITOcap; MedicareLevyAct1986ss6/7 combined annual taxable income"
          else "ITAA 1936 Div 6AA (s. 102AC, s. 102AG (2) (a) (i), (2AA), (3), (4): declared qualifying estate-derived trust income is excepted); ITRA 1986 s. 13, Sch 11 (nil to $416, 66 % of the excess to $1,307, then 45 % of the whole); excepted income at ordinary rates (1.x model)")

/-! ## Early stage investors -/

def esicOffset (g : CanonGlobal) (p : Nat) : Int :=
  let xs := personItems g "esicInvestment" p
  let tot := sumI xs (fun x => pos (TaxKernel.K.«amount».int x))
  let soph := xs.any (boolField · "sophisticated")
  if !soph && tot > 50000 then 0 else min 200000 (mulBp tot 2000)

/-! ## Company rules -/

def rdAdj (g : CanonGlobal) (prior : List Charge) : Int :=
  let co := g.company
  let rd := pos (TaxKernel.K.«rdExpenditure».int (coRaw g))
  -- ITAA1997s.355-35(3): "an exempt entity cannot be an R&D entity";
  -- s.355-100 limits this offset to an R&D entity. Both FY2024-25/FY2025-26,
  -- official volume7 versions2025-01-01/2026-07-01; sources/hashes ownau/law_fetches.md.
  -- exemptEntity is the declared statutory entity status, not exempt control of a taxable entity.
  if co.flags.contains "exemptEntity" || TaxKernel.K.«exemptEntity».bool (coRaw g) || rd < 20000 then 0 else
  let rate := AuGlobal.Corporate.rateOf co
  let addBack := mulBp rd rate
  if co.turnover < 20000000 then addBack - mulBp rd (rate + 1850)
  else
    let tot := max 1 (TaxKernel.K.«totalExpenses».int (coRaw g) (pos (co.turnover - co.profit)))
    let low := min rd (tot * 200 / 10000)
    let offset := mulBp low (rate + 850) + mulBp (rd - low) (rate + 1650)
    let cit := (prior.filter (·.oecd == .cit)).foldl (fun a c => a + c.due) 0
    addBack - min offset (pos (cit + addBack))

/-- ITAA 1997 s. 6-5(2): assessable income includes ordinary income "derived ... during the income year";
s. 8-1(1) permits a deduction for a "loss or outgoing" incurred in producing assessable income.
`company.profit` supplies the year's derived business profit. A booking deferral supplies no
loss or outgoing against that amount. Additional contract profit derived in the year but not
already in that input is provided by `contractProfitOnCompletion`.
Official versions 2025-01-01 and 2026-07-01, volume 1:
https://www.legislation.gov.au/C2004A05138/2025-01-01/2025-01-01/text/original/epub/OEBPS/document_1/document_1.html
SHA256 6a31ff1e262cd6c6c3e06b470376c32d5c455ee432fb961ee7647b2473df7eb3;
https://www.legislation.gov.au/C2004A05138/2026-07-01/2026-07-01/text/original/epub/OEBPS/document_1/document_1.html
SHA256 9995335daba7a8896f899bad65e0b2ddb2d9e80886831114f35661f28a7530f9. -/
def contractAdj (g : CanonGlobal) : Int :=
  let r := AuGlobal.Corporate.rateOf g.company
  let onC := TaxKernel.K.«contractProfitOnCompletion».int (coRaw g)
  mulBp onC r

/-- PRRT Imposition (Excise) / (Customs) Acts 2012 s. 5: "The rate of tax in respect of the taxable profit of a person of a year of tax in relation to a petroleum project is 40%." (bp) -/
def prrtRate : Int := 4000

def prrt (c : Json) : Int :=
  let rec_ := pos (TaxKernel.K.«prrtReceipts».int c)
  let carried := pos (TaxKernel.K.«prrtCarried».int c)
  let up := carried + mulBp carried (TaxKernel.K.«prrtUpliftBp».int c)
  let ded0 := pos (TaxKernel.K.«prrtExpenditure».int c) + up
  let ded := if TaxKernel.K.«lngProject».bool c then min ded0 (rec_ * 9000 / 10000) else ded0
  mulBp (pos (rec_ - ded)) prrtRate

/-- WET Act 1999 s 19-15 (2)-(3): producer rebates capped at $350,000 a financial year (a producer or a group of
associated producers) for the income years of the 2025 and 2026 keys (2024-25, 2025-26). Act No. 12, 2026 Sch 6
item 1 substitutes $400,000 (in force 1.4.2026), but item 2 applies it only "to assessable dealings made on or
after 1 July 2026", i.e. from 2026-27 (the 2027 key, which carries no optional-input layer). Texts:
law/wet_act_s19-15_v2017_gl_20261212.md, law/wet_act_s19-15_gl_20261212.md,
law/fedleg/au_act_C2026A00012_asmade_20261212.txt. -/
def wet (c : Json) : Int :=
  let v := pos (TaxKernel.K.«wineWholesaleValue».int c)
  let t := mulBp v 2900
  pos (t - min t (350000 * TaxKernel.K.«wineRebateShareBp».int c 10000 / 10000))

def gstAdj (g : CanonGlobal) : Int :=
  let s := sumI (jArr (coRaw g) "sales") fun j =>
    let n := pos (TaxKernel.K.«net».int j)
    if TaxKernel.K.«goingConcern».bool j then -(mulBp n 1000)
    else if TaxKernel.K.«marginScheme».bool j then pos (n - TaxKernel.K.«acquisitionPrice».int j) / 11 - mulBp n 1000 else 0
  let i := sumI (jArr (coRaw g) "inputs") fun j => if TaxKernel.K.«secondHandFromUnregistered».bool j then -(pos (TaxKernel.K.«net».int j) / 11) else 0
  s + i

def coKeys : List String :=
  ["rdExpenditure", "contractProfitDeferred", "contractProfitOnCompletion", "prrtReceipts", "wineWholesaleValue"]

def coCharges (g : CanonGlobal) (prior : List Charge) : List Charge :=
  if g.entity != .company then [] else
  let c := coRaw g
  -- ITAA1997s.995-1 declared complete income exemption; separately imposed PRRT retained.
  let rate := if AuGlobal.Corporate.declaredExempt g then 0 else AuGlobal.Corporate.rateOf g.company
  let p := prrt c
  (if TaxKernel.K.«rdExpenditure».hasEntry c && TaxKernel.K.«rdExpenditure».int c 0 != 0 then [flatCharge .cit "Research and development tax offset (net of the deduction it replaces)" (rdAdj g prior)
      (statute := "ITAA 1997 Div 355, s. 355-100 (1) (rate + 18.5 points under $20 m aggregated turnover, refundable; otherwise + 8.5 / 16.5 points by R&D intensity, non-refundable), s. 355-715")] else [])
  ++ (if TaxKernel.K.«contractProfitDeferred».hasEntry c || TaxKernel.K.«contractProfitOnCompletion».hasEntry c then [flatCharge .cit "Company tax: additional contract income" (if AuGlobal.Corporate.declaredExempt g then 0 else contractAdj g)
      (statute := "ITAA 1997 ss. 6-5(2), 8-1(1), 995-1; ITRA 1986 s. 23(2)")] else [])
  ++ (if TaxKernel.K.«prrtReceipts».hasEntry c then [flatCharge .cit "Petroleum resource rent tax" p (statute := "Petroleum Resource Rent Tax Act 1987 s. 4 (40 %); PRRTAA 1987 (deductible and carried-forward expenditure with uplift; LNG deduction cap 90 % from 1 July 2023)"),
      flatCharge .cit "Company tax: PRRT deducted" (-(mulBp p rate)) (statute := "ITAA 1997 s. 40-750")] else [])
  ++ (if TaxKernel.K.«wineWholesaleValue».hasEntry c then [flatCharge .excise "Wine equalisation tax (after the producer rebate)" (wet c) (statute := "A New Tax System (Wine Equalisation Tax) Act 1999: 29 % of the wholesale value; s. 19-15 producer rebate up to $350,000, s. 19-20 associated producers")] else [])
  ++ (let a := gstAdj g; if a != 0 then [flatCharge .vat "GST: margin scheme, going concern, second-hand goods credits" a (statute := "GST Act 1999 Div 75 (s. 75-10), s. 38-325, Div 66 (s. 66-10)")] else [])

/-! ## Entities on a company line (`"entityKind"`) and other company inputs

* `trust`: ITAA 1936 s. 97: beneficiaries presently entitled to a share of the trust income are assessed on that share
  of its net income (on their own lines); s. 99A: the trustee pays 47 % on the share to which no beneficiary is presently
  entitled (`presentEntitlementBp`, default zero). No company tax.
* `mit` (managed investment trust): fund payments to foreign members (`foreignMembersBp`) bear MIT withholding (TAA 1953
  Sch 1 s. 12-385; Income Tax (Managed Investment Trust Withholding Tax) Act 2008 s. 4): 15 %, and 30 % on
  non-concessional MIT income such as cross-staple rent (`ncmiShareBp`) from 1 July 2019 (`lawDate` before: 15 %).
* `foundation` with flag `exemptEntity`: income exempt (Div 50, s. 50-5); gifts to it are deductible to the donor
  (s. 30-15, household `charitable`).
* Consolidated groups (Pt 3-90, s. 705-35): an asset of a joining entity takes the tax cost setting amount as its cost
  (`assetSaleProceeds`, `assetCostBase`, `taxCostSetting`).
* Luxury car tax (A New Tax System (Luxury Car Tax) Act 1999 s. 5-10): 33 % of the GST-exclusive part of the LCT value
  above the threshold ($80,567; fuel-efficient cars the higher threshold); items supplied separately from the car are
  outside the LCT value (`purchases[]` with `separatelySuppliedParts`, `fuelEfficient`).
-/

def ek (g : CanonGlobal) : String := TaxKernel.K.«entityKind».str g.raw ""
def noCompanyTax (g : CanonGlobal) : Bool :=
  ek g == "trust" || ek g == "mit" || (ek g == "foundation" && g.company.flags.contains "exemptEntity")

def entityCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  let c := coRaw g
  let p := g.company.profit
  match ek g with
  | "trust" =>
    let undist := pos (p - p * min 10000 (pos (TaxKernel.K.«presentEntitlementBp».int c 0)) / 10000)
    [flatCharge .pit "Trustee tax (no beneficiary presently entitled)" (mulBp undist 4700) (base := undist)
      (statute := "ITAA 1936 s. 97, s. 99A (47 %)")]
  | "mit" =>
    let fp := mulBp (pos p) (TaxKernel.K.«foreignMembersBp».int c 10000)
    let ncmi := if lawDate g < "2019-07-01" then 0 else mulBp fp (TaxKernel.K.«ncmiShareBp».int c 0)
    [flatCharge .cit "MIT withholding on fund payments to foreign members" (mulBp (fp - ncmi) 1500 + mulBp ncmi 3000) (base := fp)
      (statute := "TAA 1953 Sch 1 s. 12-385; Income Tax (Managed Investment Trust Withholding Tax) Act 2008 s. 4 (15 %; 30 % on non-concessional MIT income from 1 July 2019)")]
  | _ => []

def mecCharges (g : CanonGlobal) : List Charge :=
  let c := coRaw g
  -- ITAA1997s.995-1: declared complete statutory-income exemption includes this gain.
  if g.entity != .company || AuGlobal.Corporate.declaredExempt g || !(TaxKernel.K.«assetSaleProceeds».hasEntry c) then [] else
  let cost := if TaxKernel.K.«taxCostSetting».hasEntry c then TaxKernel.K.«taxCostSetting».int c else TaxKernel.K.«assetCostBase».int c
  [flatCharge .cit "Company tax: gain on an asset sold" (mulBp (pos (TaxKernel.K.«assetSaleProceeds».int c - cost)) (AuGlobal.Corporate.rateOf g.company))
    (statute := "ITAA 1997 s. 102-5, Pt 3-90 (s. 705-35 tax cost setting amount); ITRA 1986 s. 23 (2); a capital loss is not deducted from other income: it reduces capital gains and is carried forward (s. 102-5 (1), s. 102-10, s. 102-15)")]

def lctCharges (yr : Nat) (g : CanonGlobal) : List Charge :=
  let rs := jArr g.raw "purchases"
  g.purchases.zipIdx.filterMap fun (p, i) =>
    let j := rs.getD i Json.null
    if !(TaxKernel.K.«separatelySuppliedParts».hasEntry j) then none else
    let v := pos (p.price - TaxKernel.K.«separatelySuppliedParts».int j)
    let thr := if TaxKernel.K.«fuelEfficient».bool j then lctFuelEfficient yr else 80567
    some (flatCharge .goodsOther s!"Luxury car tax (purchase {i + 1})" (pos (v - thr) * 10 / 11 * 33 / 100) (base := v)
      (statute := "A New Tax System (Luxury Car Tax) Act 1999 s. 5-10 (33 % of the LCT value above the threshold, GST-exclusive)"))

/-! ## The family -/

def family (yr : Nat) (pit : List String → Json → Json) : Family :=
  { name := "optional statutory inputs (AU)", covers := [],
    run := fun args g prior =>
      let h := hhRaw g
      let pitAdj := if !g.companyOnly && anyPit g then pitTax pit args (adjustedHousehold g) - pitTax pit args h else 0
      let pitNow := pitTax pit args (if anyPit g then adjustedHousehold g else h)
      let esic := (List.range (nAdults g)).foldl (fun a p => a + esicOffset g p) 0
      (if !g.companyOnly && anyPit g then [flatCharge .pit "Income tax: deductions and inclusions of the optional inputs" pitAdj (statute := pitStatute)] else [])
      ++ (if !g.companyOnly && esic > 0 then [flatCharge .pit "Early stage investor tax offset" (-(min esic (pos pitNow))) (statute := "ITAA 1997 Subdiv 360-A (ss. 360-15, 360-20, 360-25)")] else [])
      ++ (if g.companyOnly then [] else fbtCharges yr g ++ superCharges yr g ++ childCharges pit args g)
      ++ coCharges g prior ++ entityCharges g ++ mecCharges g ++ lctCharges yr g }

/-! ## Gains: small business concessions and pre-CGT assets (the disposal's gain is set to the amount the
s. 102-5 method statement leaves after them; the stacked family then applies the discount) -/

def adjustGain (raw : Json) (d : Disposal) : Disposal :=
  let gain := d.proceeds - d.cost - d.costs
  if gain ≤ 0 then d else
  if TaxKernel.K.«acquiredDate».str raw "9999" < "1985-09-20" then { d with proceeds := d.cost + d.costs } else
  if !(TaxKernel.K.«activeAsset».bool raw) then d else
  let sbe := TaxKernel.K.«aggregatedTurnover».int raw 0 < 2000000 || (TaxKernel.K.«netAssetValue».hasEntry raw && TaxKernel.K.«netAssetValue».int raw ≤ 6000000)
  if !sbe then d else
  if d.heldMonths ≥ 180 && TaxKernel.K.«ownerAge».int raw 0 ≥ 55 && TaxKernel.K.«retiring».bool raw then { d with proceeds := d.cost + d.costs } else
  let afterDisc := if d.heldMonths ≥ 12 then gain / 2 else gain
  let afterRed := afterDisc / 2
  let left := pos (afterRed - min 500000 (pos (TaxKernel.K.«retirementExemption».int raw)))
  -- the stacked rule applies the discount again: give it twice what is left for a discount gain
  let target := if d.heldMonths ≥ 12 then 2 * left else left
  { d with proceeds := d.cost + d.costs + target }

def gainKeys : List String := ["acquiredDate", "activeAsset"]

def adjustDisposals (g : CanonGlobal) : CanonGlobal :=
  let rs := jArr g.raw "disposals"
  if !(rs.any fun r => gainKeys.any (has r ·)) then g else
  { g with disposals := (g.disposals.zipIdx.map fun (d, i) => adjustGain (rs.getD i Json.null) d) }

def wrap (f : Family) : Family :=
  if (f.id == some TaxKernel.Global.stackFamilyId) then { f with run := fun a g p => f.run a (adjustDisposals g) p }
  else if f.id == some AuGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding then
    { f with run := fun a g p => if g.entity == .company && noCompanyTax g then [] else f.run a g p }
  else f

/-! ## Age Pension (kernel 2.18.0 benefits channel)

Social Security Act 1991 (Cth) Pt 2.2 and s. 1064 (Pension Rate Calculator A), for a line that claims it (`agePension`
true on the line or household) and an adult of pension age (s. 23 (5A): 67):
* maximum rate = maximum basic rate + pension supplement + energy supplement (single, or each member of a couple);
* income test (Module E): ordinary income (wages after the Work Bonus of $300 a fortnight, self-employment, pensions)
  plus deemed income on financial assets (s. 1076, s. 1082: the lower rate up to the deeming threshold, the upper rate
  above) above the ordinary income free area reduces the rate by 50 % (a couple's combined income, combined free area);
* assets test (Module F): assessable assets (all but the principal home; debts secured on an asset deducted) above the
  homeowner or non-homeowner threshold reduce the rate by $3 a fortnight per $1,000 (or part);
* the lower of the two rates (the higher reduction) is paid; a couple of whom one is of pension age gets half the
  combined result.
Rates by income year, weighted by the days each rate applied: **maximum basic rates** (Social Security Guide 5.2.2.10,
archived copy of 30 November 2025, sha256 42d8233031…): $26,535.60 / $20,001.80 a year from 20/03/2024, $27,224.60 /
$20,521.80 from 20/09/2024, $27,333.80 / $20,605.00 from 20/03/2025, $28,072.20 / $21,161.40 from 20/09/2025 (single /
each of a couple; read); **pension supplement** (Guide 5.2.8.10, archived 3 September 2025): $2,121.60 / $1,599.00 from
20/03/2024, $2,163.20 / $1,630.20 from 20/09/2024, $2,173.60 / $1,638.00 from 20/03/2025 (read; later rates not
read, the 20/03/2025 rate kept: **unverified**). **Unverified** (guides.dss.gov.au refuses automated access (403) and
servicesaustralia.gov.au did not answer; no archived copy found): energy supplement $366.60 / $275.60 a year; income free
area $212 / $372 a fortnight (2024-25), $218 / $380 (2025-26); assets thresholds homeowner $314,000 / $470,000, other
$566,000 / $722,000 (2024-25), $321,500 / $481,500 and $579,500 / $739,500 (2025-26); deeming thresholds $62,600 /
$103,800 (2024-25), $64,200 / $106,200 (2025-26); deeming rates 0.25 % / 2.25 %, from 20 September 2025 0.75 % / 2.75 %;
Work Bonus $300 a fortnight. The 2026 key's rates after 20 March 2026 are not known: the 20/09/2025 rates are kept.
-/

/-- (days, single, couple each) in cents a year -/
def apBasic (yr : Nat) : List (Int × Int × Int) :=
  if yr ≥ 2026 then [(81, 2733380, 2060500), (284, 2807220, 2116140)]
  else [(81, 2653560, 2000180), (181, 2722460, 2052180), (103, 2733380, 2060500)]
def apSupp (yr : Nat) : List (Int × Int × Int) :=
  if yr ≥ 2026 then [(365, 217360, 163800)]
  else [(81, 212160, 159900), (181, 216320, 163020), (103, 217360, 163800)]
def weighted (l : List (Int × Int × Int)) (couple : Bool) : Int :=
  l.foldl (fun a (d, s, c) => a + d * (if couple then c else s)) 0 / 365
/-- maximum annual rate of one person, dollars -/
def apMax (yr : Nat) (couple : Bool) : Int :=
  (weighted (apBasic yr) couple + weighted (apSupp yr) couple + (if couple then 27560 else 36660)) / 100
def apFree (yr : Nat) (couple : Bool) : Int := 26 * (if yr ≥ 2026 then (if couple then 380 else 218) else (if couple then 372 else 212))
def apThreshold (yr : Nat) (couple home : Bool) : Int :=
  if yr ≥ 2026 then (if home then (if couple then 481500 else 321500) else (if couple then 739500 else 579500))
  else (if home then (if couple then 470000 else 314000) else (if couple then 722000 else 566000))
/-- deemed income a year on financial assets f -/
def apDeemed (yr : Nat) (couple : Bool) (f : Int) : Int :=
  let thr := if yr ≥ 2026 then (if couple then 106200 else 64200) else (if couple then 103800 else 62600)
  let lo := min f thr
  let hi := pos (f - thr)
  if yr ≥ 2026 then (81 * (lo * 25 + hi * 225) + 284 * (lo * 75 + hi * 275)) / (365 * 10000)
  else (lo * 25 + hi * 225) / 10000
def financialKinds : List AssetKind := [.deposits, .listedShares, .unlistedShares, .bonds, .pensionFund]

def agePension (yr : Nat) : BenefitRule :=
  { name := "Age Pension",
    statute := "Social Security Act 1991 (Cth) Pt 2.2, s. 23 (5A) (age 67), s. 1064 (Pension Rate Calculator A: Modules A-F), s. 1076, s. 1082 (deeming); rates: Social Security Guide 5.2.2.10, 5.2.8.10 (other parameters unverified)",
    amount := fun g =>
      if !(TaxKernel.K.«agePension».bool g.raw || TaxKernel.K.«agePension».bool g.household.raw) then none else
      let as := (TaxKernel.K.«adults».arr g.household.raw).toList
      let elig : Int := (as.filter fun a => TaxKernel.K.«age».int a 0 ≥ 67).length
      if elig == 0 then some 0 else
      let couple := as.length == 2 && (TaxKernel.K.«married».bool g.household.raw || TaxKernel.K.«cohabiting».bool g.household.raw)
      let fin := g.assets.foldl (fun s a => s + (if financialKinds.contains a.kind then pos (a.value - a.debt) else 0)) 0
      let income := as.foldl (fun s a => s + pos (TaxKernel.K.«wages».int a - 7800) + TaxKernel.K.«selfEmployment».int a + TaxKernel.K.«pension».int a) 0
        + apDeemed yr couple fin
      let incRed := pos (income - apFree yr couple) / 2
      let assess := g.assets.foldl (fun s a => s + (if a.kind == .home then 0 else pos (a.value - a.debt))) 0
      let home := g.assets.any (·.kind == .home)
      let over := pos (assess - apThreshold yr couple home)
      let astRed := 78 * ((over + 999) / 1000)
      let red0 := max incRed astRed
      let red := if couple then red0 * elig / 2 else red0
      some (pos (apMax yr couple * elig - red)),
    notes := fun g => if (TaxKernel.K.«agePension».bool g.raw || TaxKernel.K.«agePension».bool g.household.raw) && g.assets.isEmpty then
      ["Age Pension: no assets given (the assets test and deeming see none)"] else [] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard apDeemed 2025 false 100000 == 998
#guard apMax 2025 false == 29626
#guard apThreshold 2025 false true == 314000

def withCover (m : GlobalModel) (yr : Nat) (pit : List String → Json → Json) : GlobalModel :=
  let m1 : GlobalModel := ({ m with families := m.families.map wrap ++ [family yr pit] }).withBenefits [agePension yr]
  { m1 with unsupported := fun a g => m.unsupported a g ++ benefitNotes [agePension yr] g }

/-- Income year 2026-27 (key 2027), model review, 2 Dec 2026: the 2027 model carries no optional-input layer, so a minor's
unearned income was not taxed at all on that key. ITAA 1936 s. 102AC (1) (prescribed person: under 18 at the end of the
income year), s. 102AE (1) (eligible assessable income: `unearnedIncome`, or the child's own `interest` / `dividends`);
ITRA 1986 s. 13, Sch 11 Part I (nil to $416, 66 % of the excess to $1,307, then 45 % of the whole: `div6aa`); excepted
trust income at the 2026-27 ordinary rates; Medicare Levy Act 1986 ss. 6-7 on the child's whole taxable income (the
2026-27 line's own levy for a person with that income). -/
def childCharges27 (pit : List String → Json → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  ((TaxKernel.K.«children».arr (hhRaw g)).toList.zipIdx.filter (fun (c, _) => TaxKernel.K.«unearnedIncome».hasEntry c || TaxKernel.K.«exceptedTrustIncome».hasEntry c || TaxKernel.K.«interest».hasEntry c || TaxKernel.K.«dividends».hasEntry c)).map
    fun (c, i) =>
      let ex := pos (TaxKernel.K.«exceptedTrustIncome».int c)
      let u := pos (TaxKernel.K.«unearnedIncome».int c) + pos (TaxKernel.K.«interest».int c) + pos (TaxKernel.K.«dividends».int c)
      let age := TaxKernel.K.«age».int c 10
      let mk := fun (se int : Int) => Json.mkObj [("id", "child"), ("adults", Json.arr #[Json.mkObj [("age", toJson age), ("selfEmployment", toJson se), ("interest", toJson int)]]), ("children", Json.arr #[])]
      let ord := if ex == 0 then 0 else pitTax pit args (mk ex 0)
      let whole := ((pit args (mk 0 (ex + u))).getObjValD TaxKernel.K.«detail».name)
      let levy := if age < 18 && c.getObjValD TaxKernel.K.«taxResident».name != Json.bool false then
        pos (intField ((TaxKernel.K.«persons».arr whole).getD 0 Json.null) "medicareLevy") else 0
      flatCharge .pit s!"Income tax of a minor (child {i + 1})" (ord + div6aa u + levy)
        (statute := "ITAA 1936 Div 6AA (ss. 102AC, 102AE); ITRA 1986 s. 13, Sch 11 Part I (nil to $416, 66 % of the excess to $1,307, then 45 % of the whole); Medicare Levy Act 1986 ss. 6-7; income year 2026-27")

def minors27 : Family :=
  { name := "minors (Div 6AA), 2026-27", covers := [],
    run := fun args g _ => if g.companyOnly then [] else childCharges27 AuGlobal.Y2027.pitLine27 args g }

def withMinors27 (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [minors27] }

def dated : DatedModel :=
  { base := withCover AuGlobal.model 2025 AuGlobal.pitLine,
    years := [withCover AuGlobal.Y2026.model 2026 AuGlobal.Y2026.pitLine26, withMinors27 AuGlobal.Y2027.model] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026, 2027]
#guard div6aa 416 == 0
#guard div6aa 1307 == 588
#guard div6aa 1308 == 589
#guard gross2 15900 == 30000
#guard prepaidDed (Json.mkObj [("amount", (12000 : Nat)), ("serviceMonths", (12 : Nat)), ("monthsInYear", (3 : Nat))]) == 12000
#guard prepaidDed (Json.mkObj [("amount", (12000 : Nat)), ("serviceMonths", (12 : Nat)), ("monthsInYear", (3 : Nat)), ("taxShelter", true)]) == 3000
#guard superTax 2025 (Json.mkObj [("amount", (100000 : Nat)), ("balance", (3800000 : Nat)), ("pensionPhase", true)]) == 7500
#guard wet (Json.mkObj [("wineWholesaleValue", (1000000 : Nat))]) == 0
#guard wet (Json.mkObj [("wineWholesaleValue", (2000000 : Nat))]) == 230000

-- PwC: "general transfer balance cap (AUD 2 million for 2025/26 ...)"; household year key 2026 = 2025-26.
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: Australia, 2026)
#guard tbc 2026 == 2000000
-- PwC: "AUD 91,387 for fuel-efficient vehicles ... in the 2025/26 financial year"; year key 2026 = 2025-26.
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: Australia, 2026)
#guard lctFuelEfficient 2026 == 91387

end AuGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : AuGlobal.Cover.mulBp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : AuGlobal.Cover.mulBp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : AuGlobal.Cover.mulBp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: rounding to the nearest unit, 1 x 0.4999 = 0.4999 -> 0 and 1 x 0.5001 = 0.5001 -> 1)
example : AuGlobal.Cover.mulBp 1 4999 = 0 := by decide
example : AuGlobal.Cover.mulBp 1 5001 = 1 := by decide
-- B1 helper tests: end
