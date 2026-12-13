import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Ethiopia: employment income tax (Schedule "A"), business income tax of individuals (Schedule "C"), and private-sector
employee pension contribution, Federal Income Tax Proclamation No. 979/2016 as amended by Income Tax (Amendment)
Proclamation No. 1395/2025, Ethiopian fiscal year 2018 E.C. (8 July 2025 - 7 July 2026)

Year: the federal tax year runs from 8 July (Proclamation 1395/2025 art. 4: "all other provisions of this amendment
shall be applicable on income derived as of July 8, 2025"); the year beginning in 2025 is modelled (CONTRACTWORLD).
Federal law: the model is federal income tax (Addis Ababa / federal taxpayers); the regions' own proclamations are not
modelled.

Sources (held official copies):
* Income Tax (Amendment) Proclamation No. 1395/2025, Federal Negarit Gazette 31st Year No. 64, "1st SEPTEMBER, 2025"
  (`R4/et/law/et_proc1395_2025.pdf`, sha256 `aab1118b602dc387fa5aecdf53d9f48bc4d4d604c11050fb031383504dc214f5`,
  archived from mor.gov.et 2026-10-22; `world/B10-anglophone-africa/et/law/mor_proc_1395.txt`):
  - art. 2(6) (new art. 11): "11. Employment Income Tax Rates. The monthly rate of employment income tax is: Monthly
    Income from Employment (in Birr) | 0 -2,000 0% | 2,001-4,000 15% | 4,001-7,000 20% | 7,001-10,000 25% | 10,001
    -14,000 30% | Over 14,000 35%".
  - art. 2(10) (new art. 19(2)): "2/ The rate of business income tax applicable on individuals with the exception of
    Category 'B' taxpayers shall be the following: Taxable Business Income (per year) Birr | 0-24,000 0% | 24,001-48,000
    15% | 48,001-84,000 20% | 84,001-120,000 25% | 120,001-168,000 30% | Over 168,000 35%".
  - art. 4(3): "Subject to the provisions of Sub-Articles (1) and (2) of this Article all other provisions of this
    amendment shall be applicable on income derived as of July 8, 2025."
* Federal Income Tax Proclamation No. 979/2016, Federal Negarit Gazette 22nd Year No. 104, 18 August 2016
  (`world/B10-anglophone-africa/et/law/mor_proc_979.pdf`, sha256
  `29e01d8decc53e3938c71070835c1a94b8abf53ebfff0995ffa839525b90e981`; `mor_proc_979.txt`):
  - art. 8(1)-(2): schedular taxation; sources within the same Schedule are aggregated, separate Schedules are taxed
    separately ("በአንድ ሠንጠረዥ ውስጥ ከሚወድቁ ከተለያዩ የገቢ ምንጮች ገቢ ያገኘ እንደሆነ ሁሉም ገቢዎች ተጣምረው በዚያው ሠንጠረዥ ሥር የዓመቱን ግብር ይከፍላል").
  - art. 10(2)-(3): employment income tax is computed on gross monthly employment income ("በተቀበለው ጠቅላላ ወርሃዊ ገቢ ላይ"); no
    deduction is allowed for employee expenditure ("ማንኛውም ወጪ በተቀናሽ ሊያዝለት አይችልም").
  - art. 12(2) and art. 65(1)(c): employment income excludes exempt income; art. 65(1)(c) ("በየወሩ በቀጣሪው የሚዋጣ የጡረታ መዋጮ
    ወይም የፕሮቪደንት ፈንድ") exempts employer retirement contributions up to 15 % of monthly salary, not the employee's own 7 %
    contribution.
  - art. 18, 19(2), 20(1): annual Schedule C business income tax on an individual's taxable business income (gross
    business income less allowable deductions; Category A individuals with turnover >= 2,000,000 Birr, professional
    services, VAT-registered businesses, and Category B net-income filers under art. 3(1), art. 50(4) and art. 86(3) as
    amended by Proclamation 1395/2025).
* Private Organization Employees' Pension Proclamation No. 1268/2022, Federal Negarit Gazette 28th Year No. 16, 18 March
  2022 (`R4/fetch/et11/pr1268.pdf`, sha256 `ef3cbe6c9f39dccbc03960b1fbd9e5360832024afc17378202738be666765794`;
  `pr1268.txt`) art. 2(7) ("without the deduction of any amounts in respect of income tax and any other matter", no
  salary cap) and art. 10: "1/ by the employer, 11%; 2/ by the employee, 7%." Self-employed coverage is voluntary (art.
  4(3)).

Reading: neither Proclamation 979/2016, 1395/2025, nor 1268/2022 truncates monthly salary or monthly Santim (cents) to
whole Birr each month. For an annual wage `w` paid evenly over 12 months (`m = w / 12`), 12 × monthly art. 11 in exact
rationals equals `schedAnnual` (12 × each monthly bracket bound, matching the annual art. 19(2) table), and 12 × 7 % of
`w / 12` equals 7 % of `w`, rounded down once to whole Birr on the annual contract output.
-/

namespace EtTax
open TaxKernel

/-- Proclamation 1395/2025 art. 2(6) (new art. 11), monthly. -/
def sched : Schedule :=
  Schedule.ofList [(0, 0), (2000, 1500), (4000, 2000), (7000, 2500), (10000, 3000), (14000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
/-- 12 × monthly Schedule A (for an annual wage paid evenly over 12 months without monthly Birr truncation) and annual
Schedule C individual business income tax rates (Proclamation 1395/2025 art. 2(10), new art. 19(2)). -/
def schedAnnual : Schedule :=
  Schedule.ofList [(0, 0), (24000, 1500), (48000, 2000), (84000, 2500), (120000, 3000), (168000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem schedAnnual_valid : TaxKernel.Schedule.wf schedAnnual = true := by decide
/-- 2 × annual Schedule B bracket bounds for two equal co-owners (net taxable rent `N`: `2 × taxAnnual(N/2)`). -/
def schedAnnual2 : Schedule :=
  Schedule.ofList [(0, 0), (48000, 1500), (96000, 2000), (168000, 2500), (240000, 3000), (336000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem schedAnnual2_valid : TaxKernel.Schedule.wf schedAnnual2 = true := by decide
/-- 4 × annual Schedule B bracket bounds for two equal co-owners on gross rent with the 50 % deduction
(gross rent `G` less fees `F`: `floor(2 × taxAnnual((G - 2F) / 4)) = floor(schedAnnual4(G - 2F) / 2)`). -/
def schedAnnual4 : Schedule :=
  Schedule.ofList [(0, 0), (96000, 1500), (192000, 2000), (336000, 2500), (480000, 3000), (672000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem schedAnnual4_valid : TaxKernel.Schedule.wf schedAnnual4 = true := by decide
/-- The replaced art. 11 of Proclamation 979/2016 (income derived before 8 July 2025; kept for comparison). -/
def sched979 : Schedule :=
  Schedule.ofList [(0, 0), (600, 1000), (1650, 1500), (3200, 2000), (5250, 2500), (7800, 3000), (10900, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched979_valid : TaxKernel.Schedule.wf sched979 = true := by decide
/-- Proclamation 1268/2022 art. 10(2). -/
def pensionEmployee : Int := 700

def taxMonth (m : Int) : Int := sched.tax Rule.unitDown (pos m)
def pensionMonth (m : Int) : Int := divR .down (pensionEmployee * pos m) BP
def taxAnnual (w : Int) : Int := schedAnnual.tax Rule.unitDown (pos w)
def pensionAnnual (w : Int) : Int := divR .down (pensionEmployee * pos w) BP

/-- Ordinary building rental of one individual with no required or elected books: Proclamation 979/2016 art. 15(5)-(7)
    allows 50 % of gross building and furniture rent for maintenance/depreciation and qualifying government fees;
    source: Federal Negarit Gazette 18 August 2016, `world/B10-anglophone-africa/et/law/mor_proc_979.pdf`, SHA-256
    29e01d8decc53e3938c71070835c1a94b8abf53ebfff0995ffa839525b90e981, https://www.mor.gov.et/domestic-proclamations.
    Art. 15(5)(b): "ከመሳሪያ ኪራይ ከሚገኘው ጠቅላላ ገንዘብ ላይ ሃምሳ በመቶ". The annual individual rates in
    Proclamation 1395/2025 art. 2(8), new art. 14(2), apply from 8 July 2025 per art. 4(3), and are unchanged in 2026:
    "0-24,000 0%", "24,001-48,000 15%", "48,001-84,000 20%", "84,001-120,000 25%", "120,001-168,000 30%",
    "Over 168,000 35%"; Federal Negarit Gazette 1 September 2025, `R4/et/law/et_proc1395_2025.pdf`, SHA-256
    aab1118b602dc387fa5aecdf53d9f48bc4d4d604c11050fb031383504dc214f5,
    https://www.mor.gov.et/domestic-proclamations. Under Proclamation 1395/2025 art. 2(2), new art. 3(1)(a)-(b),
    and art. 2(30), new art. 86(3), an individual whose annual turnover is less than Birr 2,000,000
    ("አመታዊ ጠቅሊሊ ገቢው ከብር ፪ ሚሉዮን (ሁሇት ሚሉዮን ብር) የሚያንስ ሰው ነው") is Category B and not required to keep books of
    account, whereas annual turnover of Birr 2,000,000 or more is Category A (required to keep books, barring art. 15(5)
    under art. 15(6)). `etRentalBuilding` defaults to true (ordinary building/residential rent under art. 15(8); set false
    for statutory exclusions); `etRentalNotRequiredAndNoBooks` defaults to true when gross rent is below Birr 2,000,000
    (set false if books are kept). `etRentalIncomeIsNet` confirms the input is already taxable rent after allowed expenses
    under art. 15(1) ("ለግብር ከፋዩ የተፈቀደው ጠቅላላ ወጪ ተቀናሽ ተደርጎ"), so no deduction is repeated.
    `etRentalGovernmentFees` gives other deductible government fees for gross rent only and defaults to zero.
    For a two-adult household (`c.adults.length == 2`), Schedule B rental income is split equally between the two
    resident co-owners under art. 13(1)-(2) ("በቤት ኪራይ ገቢ ላይ ግብር የሚጣለው ... ቤት በማከራየት ገቢ በሚያገኝ ሰው ላይ"),
    each owner's Category B threshold being Birr 2,000,000 (combined gross rent < Birr 4,000,000). Households with
    three or more adults and unequal ownership shares remain unsupported. -/
def out (c : HouseholdLine) : Out :=
  let empTax := sumInts (c.adults.map fun a => taxAnnual (pos a.wages))
  -- Proclamation 1395/2025 art. 2(15), new art. 50(1)-(4): tax annual gross receipts.
  -- etCategoryBEligible confirms the individual is Category B (total turnover below 2,000,000),
  -- no excluded profession, no VAT registration and no net-income election; sales give that
  -- person's annual gross receipts from goods and services. etCategoryBFirstBandEligible remains
  -- accepted for the first band only. With two adults the confirmation also states that the gross
  -- sales belong to the sole adult with nonzero selfEmployment, and the other adult has no trade.
  -- For two traders, each adult must separately supply etCategoryBEligible=true
  -- and etCategoryBGrossSales; each confirmation covers all art. 50(4) exclusions.
  -- Other multi-trader attribution and conflicting household flags remain unsupported.
  -- Article 2(11), new art. 23(4), excludes this gross regime from the minimum tax.
  -- The rates apply from 8 July 2025 (art. 4(3)) and in 2026. Federal Negarit Gazette
  -- 1 September 2025, R4/et/law/et_proc1395_2025.pdf, sha256
  -- aab1118b602dc387fa5aecdf53d9f48bc4d4d604c11050fb031383504dc214f5,
  -- https://www.mor.gov.et/domestic-proclamations. Art. 50(3) gross annual sales:
  -- "0 – 100,000 2%", "100,001 – 500,000 3%", "500,001 – 1,000,000 5%",
  -- "1,000,001 – 1,500,000 7%", "1,500,001 – 2,000,000 በታች 9%".
  let hasKey (j : Lean.Json) (k : String) : Bool :=
    match j.getObjVal? k with | .ok _ => true | _ => false
  let hasAdultB (j : Lean.Json) : Bool :=
    TaxKernel.K.«etCategoryBEligible».hasEntry j || TaxKernel.K.«etCategoryBFirstBandEligible».hasEntry j || TaxKernel.K.«etCategoryBGrossSales».hasEntry j
  let adultGross? (j : Lean.Json) : Option Int :=
    if TaxKernel.K.«etCategoryBGrossSales».hasEntry j then some (TaxKernel.K.«etCategoryBGrossSales».int j (-1)) else none
  let adultElig? (j : Lean.Json) : Option Bool :=
    if TaxKernel.K.«etCategoryBEligible».hasEntry j then some (TaxKernel.K.«etCategoryBEligible».bool j) else none
  let adultFirst? (j : Lean.Json) : Option Bool :=
    if TaxKernel.K.«etCategoryBFirstBandEligible».hasEntry j then some (TaxKernel.K.«etCategoryBFirstBandEligible».bool j) else none
  let optAgree {α : Type} [BEq α] (a b : Option α) : Bool :=
    match a, b with
    | some x, some y => x == y
    | _, _ => true
  let bRawAdults := (TaxKernel.K.«adults».arr c.raw).toList
  -- Article 50: individual taxpayer gross-sales regime (Proclamation 1395/2025 arts. 2(2), 2(15)).
  -- For a single adult or a two-adult household with a single trading adult, Category B facts may
  -- be supplied on the trading adult, on the household, or consistently on both. Any conflict
  -- between adult and household facts, or Category B facts on a non-trading spouse, remains unsupported.
  let bPersonFacts := bRawAdults.any hasAdultB
  let (bSingleTaxpayer, bTraderRaw?, bOtherHasB) : Bool × Option Lean.Json × Bool :=
    match c.adults, bRawAdults with
    | [_], [j0] => (true, some j0, false)
    | [_], _ => (true, none, false)
    | [a0, a1], [j0, j1] =>
      if a0.selfEmployment != 0 && a1.selfEmployment == 0 then (true, some j0, hasAdultB j1)
      else if a1.selfEmployment != 0 && a0.selfEmployment == 0 then (true, some j1, hasAdultB j0)
      else if a0.selfEmployment == 0 && a1.selfEmployment == 0 && hasAdultB j0 && !hasAdultB j1 then (true, some j0, false)
      else if a0.selfEmployment == 0 && a1.selfEmployment == 0 && !hasAdultB j0 && hasAdultB j1 then (true, some j1, false)
      else (false, none, false)
    | [a0, a1], _ =>
      ((a0.selfEmployment != 0 && a1.selfEmployment == 0) || (a1.selfEmployment != 0 && a0.selfEmployment == 0), none, bPersonFacts)
    | _, _ => (false, none, false)
  let hhGross? := c.int? "etCategoryBGrossSales"
  let hhElig? := c.bool? "etCategoryBEligible"
  let hhFirst? := c.bool? "etCategoryBFirstBandEligible"
  let aGross? := bTraderRaw?.bind adultGross?
  let aElig? := bTraderRaw?.bind adultElig?
  let aFirst? := bTraderRaw?.bind adultFirst?
  let bFactsConsistent := !bOtherHasB && optAgree aGross? hhGross? && optAgree aElig? hhElig? && optAgree aFirst? hhFirst?
  let bGross := match aGross?, hhGross? with | some g, _ => g | none, some g => g | none, none => -1
  let bGeneral := match aElig?, hhElig? with | some e, _ => e | none, some e => e | none, none => false
  let bFirst := (match aFirst?, hhFirst? with | some f, _ => f | none, some f => f | none, none => false) && decide (bGross ≤ 100000)
  let bEligible := (bGeneral || bFirst) && bSingleTaxpayer && bFactsConsistent && decide (0 ≤ bGross ∧ bGross < 2000000) -- 1395/2025 arts. 2(2), 2(15): individual taxpayer.
  let bRate := if bGross ≤ 100000 then 200 else if bGross ≤ 500000 then 300 else if bGross ≤ 1000000 then 500 else if bGross ≤ 1500000 then 700 else 900
  -- 1395/2025 art. 2(15), new art. 50(1)-(4): “የዯረጃ “ሇ” ግብር ከፋዩች ግብር
  -- የሚከፍለት በጠቅሊሊ የሽያጭ ገቢያቸው ሊይ ይሆናሌ።” Individual taxpayer sales,
  -- explicit eligible/nonprofessional/non-VAT/no net election facts, and the same
  -- rates above apply separately in each 2025 and 2026 year key. Source and hash above.
  let bPairEligible := c.adults.length == 2 && bRawAdults.length == 2 &&
    (c.bool? "etCategoryBEligible").isNone && (c.bool? "etCategoryBFirstBandEligible").isNone &&
    (c.int? "etCategoryBGrossSales").isNone && bRawAdults.all (fun j =>
      let gross := TaxKernel.K.«etCategoryBGrossSales».int j (-1)
      TaxKernel.K.«etCategoryBEligible».bool j && decide (0 ≤ gross ∧ gross < 2000000))
  let bPairTax := sumInts (bRawAdults.map fun j =>
    let gross := TaxKernel.K.«etCategoryBGrossSales».int j (-1)
    let rate := if gross ≤ 100000 then 200 else if gross ≤ 500000 then 300 else if gross ≤ 1000000 then 500 else if gross ≤ 1500000 then 700 else 900
    divR .down (rate * gross) BP)
  -- 1395/2025 art. 2(11), new art. 23(1)-(4),(6)-(8): “የማናቸውም ዴርጅት
  -- ወይም ሰው አመታዊ ጠቅሊሊ ገቢ 2.5% (ሁሇት ነጥብ አምስት በመቶ)” is the minimum;
  -- income tax paid is credited, and the gross-sales regime is excluded.
  -- 2025 from 8 July under art.4(3); 2026 unchanged per Ministry income-tax
  -- register archived 22 October 2026. Gazette 1 September 2025, R4/et/law/
  -- et_proc1395_2025.pdf, SHA-256 aab1118b602dc387fa5aecdf53d9f48bc4d4d604c11050fb031383504dc214f5,
  -- https://www.mor.gov.et/domestic-proclamations. etMinimumTaxEligible confirms
  -- one ordinary non-price-regulated individual, no gross-sales-regime election,
  -- no tax incentive or prior minimum-tax credit, and that net business income
  -- and turnover cover all the taxpayer's business sources. etMinimumTaxTurnover
  -- gives gross receipts from goods and services; all facts must be explicit.
  -- Banks, insurance, price-regulated suppliers, loss/credit and other cases remain unsupported.
  let bMinInput := (c.bool? "etMinimumTaxEligible").isSome || (c.int? "etMinimumTaxTurnover").isSome
  let bMinTurnover := (c.int? "etMinimumTaxTurnover").getD (-1)
  let bNetTax := sumInts (c.adults.map fun a => taxAnnual (pos a.selfEmployment))
  let bMinEligible := (c.year == 2025 || c.year == 2026) && c.adults.length == 1 && !bPersonFacts &&
    (c.bool? "etCategoryBEligible").isNone && (c.bool? "etCategoryBFirstBandEligible").isNone &&
    (c.int? "etCategoryBGrossSales").isNone && (c.bool? "etMinimumTaxEligible").getD false &&
    decide (0 ≤ bMinTurnover) && (c.adults.all fun a => decide (0 ≤ a.selfEmployment))
  let bMinimum := divR .down (250 * pos bMinTurnover) BP
  let busTax := if bPairEligible then bPairTax else if bEligible then divR .down (bRate * bGross) BP else if bMinEligible then max bNetTax bMinimum else bNetTax -- 1395/2025 arts. 2(11),2(15), new arts. 23,50.
  let rentBuilding := (c.bool? "etRentalBuilding").getD true
  let rentAlreadyNet := (c.bool? "etRentalIncomeIsNet").getD false
  let rentNotBooks := (c.bool? "etRentalNotRequiredAndNoBooks").getD true && decide (pos c.rentalIncome < 2000000 * Int.ofNat (max 1 c.adults.length)) -- Proclamation 1395/2025 arts. 2(2), 2(30), new arts. 3(1)(b), 86(3); 979/2016 art. 15(6).
  let rentEligible := rentBuilding && (rentAlreadyNet || rentNotBooks) && (c.adults.length == 1 || c.adults.length == 2)
  let rentFees := pos ((c.int? "etRentalGovernmentFees").getD 0)
  let rentBase := if rentAlreadyNet then pos c.rentalIncome else pos (divR .down (pos c.rentalIncome) 2 - rentFees) -- Proclamation 979/2016 art. 15(1),(5).
  let rentTax :=
    if !rentEligible then 0
    else if c.adults.length == 1 then taxAnnual rentBase
    else if rentAlreadyNet then schedAnnual2.tax Rule.unitDown (pos c.rentalIncome)
    else divR .down (schedAnnual4.tax Rule.unitDown (pos (pos c.rentalIncome - 2 * rentFees))) 2 -- Proclamation 979/2016 arts. 13(1)-(2), 15(5); 1395/2025 art. 2(8).
  let tax := empTax + busTax + rentTax
  let pen := sumInts (c.adults.map fun a => pensionAnnual (pos a.wages))
  let unsup :=
    (if !bEligible && !bPairEligible && !bMinEligible && (bMinInput || bPersonFacts || (c.adults.map (·.selfEmployment)).any (· ≠ 0) || bFirst || bGeneral || (c.bool? "etCategoryBFirstBandEligible").getD false || (c.int? "etCategoryBGrossSales").isSome) then ["Category B gross-sales regime without valid eligible sales and single owner, and 2.5 % minimum alternative tax on turnover (Proclamation 1395/2025 arts. 50 and 23) not modelled; Schedule C art. 19(2) net rates applied"] else []) ++
    (if bMinInput && !bMinEligible && (bEligible || bPairEligible) then ["Minimum alternative tax input conflicts with the gross-sales regime; art. 23 scope not established"] else []) ++
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.capitalGains ≠ 0 then ["Schedule D (other income) not modelled in 1.x PIT"] else []) ++
    (if c.rentalIncome ≠ 0 && !rentEligible then ["Schedule B rental: ordinary building and either net income or no-required-or-kept-books facts, or single or two equal owners, not established; not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions not modelled"] else [])
  let det :=
    [Out.d "employmentIncomeTax" empTax] ++
    (if busTax ≠ 0 then [Out.d "businessIncomeTax" busTax] else []) ++
    (if rentEligible && c.rentalIncome ≠ 0 then [Out.d "rentalIncomeTax" rentTax] else []) ++
    [Out.d "pensionEmployee" pen,
     Out.dStr "year" "Ethiopian fiscal year 2018 E.C. (8 July 2025 - 7 July 2026)",
     Out.dStr "note" (if bEligible || bPairEligible then "monthly art. 11 on gross salary; Category B gross sales under art. 50; private-sector pension 7 %, not deductible" else if bMinEligible then "monthly art. 11 on gross salary; Schedule C net income with art. 23 minimum on confirmed turnover; private-sector pension 7 %, not deductible" else "monthly art. 11 (Proclamation 1395/2025) on gross salary; Schedule C art. 19(2) on net self-employment; private-sector pension 7 % (Proclamation 1268/2022), not deductible")]
  Out.make c "ET" "ETB" tax (employeeSocial := pen)
    (detail := det)
    (unsupported := unsup ++ ["public servants' pension scheme not modelled (private-sector default)", "regional employment income tax not modelled (federal)",
      "wages paid evenly over 12 months (the tax is monthly and final)"])

def country : Country := { code := "ET", name := "Ethiopia (Federal Income Tax Proclamation 979/2016 as amended)", currency := "ETB", year := "2025/26 (EFY 2018)", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide
theorem schedAnnual_progressive : schedAnnual.progressive = true := by decide

/- Hand-computed: 20,000 birr a month: 300 + 600 + 750 + 1,200 + 2,100 = 4,950 (59,400 a year). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxMonth 20000 = 4950 ∧ taxAnnual 240000 = 59400
#guard taxMonth 2000 = 0 ∧ taxMonth 4000 = 300 ∧ taxMonth 14000 = 2850
#guard taxAnnual 24000 = 0 ∧ taxAnnual 48000 = 3600 ∧ taxAnnual 168000 = 34200
/- Fractional monthly Birr (no perPeriod 12 truncation): 25,220/yr = 2,101.67/mo -> 15 % of 1,220 = 183; pension on 10,260 = 718. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxAnnual 25220 = 183 ∧ pensionAnnual 10260 = 718
/- The 2025 reform: 10,000 birr a month cost 2,045 under the old table and 1,650 under the new one. -/
#guard sched979.tax Rule.unitDown 10000 = 2045 ∧ taxMonth 10000 = 1650
/- Schedule B single-adult default building rent (< 2,000,000 Birr Cat B -> 50% allowance; >= 2,000,000 Cat A -> books required). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "r1", adults := [{ age := 40, wages := 0 }], rentalIncome := 618188 }).incomeTax == 83582
#guard (out { id := "r2", adults := [{ age := 60, wages := 0 }], rentalIncome := 624094 }).incomeTax == 84616
#guard (out { id := "r3", adults := [{ age := 40, wages := 0 }], rentalIncome := 2000000 }).incomeTax == 0
/- Schedule B two equal resident co-owners (Proclamation 979/2016 arts. 13, 15(5)(b); 1395/2025 art. 2(8), new art. 14(2)):
   400,313 gross -> 200,156.50 each -> 100,078.25 taxable each -> 14,819.5625 each -> 29,639.125 -> 29,639.
   4,000,000 gross -> 2,000,000 each -> Category A (books required) -> 0 without net-income flag. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "r4", adults := [{ age := 40, wages := 0 }, { age := 38, wages := 0 }], rentalIncome := 400313 }).incomeTax == 29639
#guard (out { id := "r5", adults := [{ age := 40, wages := 0 }, { age := 38, wages := 0 }], rentalIncome := 400000 }).incomeTax == 29600
#guard (out { id := "r6", adults := [{ age := 40, wages := 0 }, { age := 38, wages := 0 }], rentalIncome := 4000000 }).incomeTax == 0

end EtTax

-- B3 band statute tests: begin (expected values: marginal-band arithmetic on the band starts and rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/et_proc1395_2025.txt: "ly rate of employment ሇሚጣሇው ግብር ተፈጻሚ የሚሆኑት income tax is: መጣኔዎች የሚከተለት ናቸው፦ በየወሩ ከመቀጠር በመቀጠር በሚገኝ ገቢ Monthly Income from Employment የሚገኝ ገቢ (ብር) ሊይ ተፈጻሚ የሚሆን Employment ( in Birr) Income መጣኔ Tax Rate 0 -2,000 0% 0 -2,000 0% 2,001-4,000 15% 2,001-4,000 15% 4,001-7,000 20% 4,001-7,000 20% 7,001-10,000 25% 7,001-10,000 25% 10,001 -14,000 30% 10,001 -14,000 30% ከ14,000 በሊይ 35% Over 14,000 35", quoted; bands as printed: from 0: 0 %; from 2,000: 15 %; from 4,000: 20 %; from 7,000: 25 %; from 10,000: 30 %; from 14,000: 35 %): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard EtTax.sched.ticks 1999 == 0
#guard EtTax.sched.ticks 2000 == 0
#guard EtTax.sched.ticks 2001 == 1500
#guard EtTax.sched.ticks 3999 == 2998500
#guard EtTax.sched.ticks 4000 == 3000000
#guard EtTax.sched.ticks 4001 == 3002000
#guard EtTax.sched.ticks 6999 == 8998000
#guard EtTax.sched.ticks 7000 == 9000000
#guard EtTax.sched.ticks 7001 == 9002500
#guard EtTax.sched.ticks 9999 == 16497500
#guard EtTax.sched.ticks 10000 == 16500000
#guard EtTax.sched.ticks 10001 == 16503000
#guard EtTax.sched.ticks 13999 == 28497000
#guard EtTax.sched.ticks 14000 == 28500000
#guard EtTax.sched.ticks 14001 == 28503500
#guard EtTax.sched.ticks 15400 == 33400000
-- provenance: statute (law/et_proc1395_2025.txt: "come tax የሚሆኑት መጣኔዎች የሚከተለት of individuals shall be the ናቸው፦ following አመታዊ ግብር Annual Taxable Rental The rates of የኪራይ ገቢ የሚከፈሌበት የኪራይ ገቢ Income (in Birr) rental Income ግብር መጣኔ (በብር) tax 0-24,000 0% 0-24,000 0% 24,001-48,000 15% 24,001-48,000 15% 48,001-84,000 20% 48,001-84,000 20% 84,001-120,000 25% 84,001-120,000 25% 120,001-168,000 30% 120,001-168,000 30% ከ168,000 በሊይ 35% Over 168,00", quoted; bands as printed: from 0: 0 %; from 24,000: 15 %; from 48,000: 20 %; from 84,000: 25 %; from 120,000: 30 %; from 168,000: 35 %): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard EtTax.schedAnnual.ticks 23999 == 0
#guard EtTax.schedAnnual.ticks 24000 == 0
#guard EtTax.schedAnnual.ticks 24001 == 1500
#guard EtTax.schedAnnual.ticks 47999 == 35998500
#guard EtTax.schedAnnual.ticks 48000 == 36000000
#guard EtTax.schedAnnual.ticks 48001 == 36002000
#guard EtTax.schedAnnual.ticks 83999 == 107998000
#guard EtTax.schedAnnual.ticks 84000 == 108000000
#guard EtTax.schedAnnual.ticks 84001 == 108002500
#guard EtTax.schedAnnual.ticks 119999 == 197997500
#guard EtTax.schedAnnual.ticks 120000 == 198000000
#guard EtTax.schedAnnual.ticks 120001 == 198003000
#guard EtTax.schedAnnual.ticks 167999 == 341997000
#guard EtTax.schedAnnual.ticks 168000 == 342000000
#guard EtTax.schedAnnual.ticks 168001 == 342003500
#guard EtTax.schedAnnual.ticks 184800 == 400800000
-- B3 band statute tests: end

-- O4C step 2 (13 Dec 2026): band-edge tick pins (ticks = sum of rate bp x slice).
-- provenance: statute (Proc. 1395/2025 art. 11 annual bands x2 / x4 as documented at schedAnnual2/schedAnnual4: 0 %, 15 %, 20 %, 25 %, 30 %, 35 %)
#guard EtTax.schedAnnual2.ticks 48001 == 1500
#guard EtTax.schedAnnual2.ticks 96000 == 72000000
#guard EtTax.schedAnnual2.ticks 96001 == 72002000
#guard EtTax.schedAnnual2.ticks 168000 == 216000000
#guard EtTax.schedAnnual2.ticks 168001 == 216002500
#guard EtTax.schedAnnual2.ticks 240000 == 396000000
#guard EtTax.schedAnnual2.ticks 240001 == 396003000
#guard EtTax.schedAnnual2.ticks 336000 == 684000000
#guard EtTax.schedAnnual2.ticks 336001 == 684003500
#guard EtTax.schedAnnual4.ticks 96001 == 1500
#guard EtTax.schedAnnual4.ticks 192000 == 144000000
#guard EtTax.schedAnnual4.ticks 192001 == 144002000
#guard EtTax.schedAnnual4.ticks 336000 == 432000000
#guard EtTax.schedAnnual4.ticks 336001 == 432002500
#guard EtTax.schedAnnual4.ticks 480000 == 792000000
#guard EtTax.schedAnnual4.ticks 480001 == 792003000
#guard EtTax.schedAnnual4.ticks 672000 == 1368000000
#guard EtTax.schedAnnual4.ticks 672001 == 1368003500
-- provenance: statute (Proc. 979/2016 art. 11 monthly table, law/et_proc979_2016.txt lines 669-675, in force to 7 July 2025: 0-600 0 %, 601-1650 10 %, 1651-3200 15 %, 3201-5250 20 %, 5251-7800 25 %, 7801-10900 30 %, over 10900 35 %)
#guard EtTax.sched979.ticks 601 == 1000
#guard EtTax.sched979.ticks 1650 == 1050000
#guard EtTax.sched979.ticks 1651 == 1051500
#guard EtTax.sched979.ticks 3200 == 3375000
#guard EtTax.sched979.ticks 3201 == 3377000
#guard EtTax.sched979.ticks 5250 == 7475000
#guard EtTax.sched979.ticks 5251 == 7477500
#guard EtTax.sched979.ticks 7800 == 13850000
#guard EtTax.sched979.ticks 7801 == 13853000
#guard EtTax.sched979.ticks 10900 == 23150000
#guard EtTax.sched979.ticks 10901 == 23153500
