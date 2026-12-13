import TaxKernel.World
import TaxKernel.Global.Types
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Bangladesh: income tax of a resident individual, income year 2025-26 (assessment year beginning 1 July 2026)

Access tier A. Statutes (Bengali; Global law holds only the English-language laws of bdlaws, and the Income Tax Act
2023 is Bengali-only there):
* Finance Ordinance 2025 (অর্থ অধ্যাদেশ, ২০২৫, Ordinance No. 28 of 2025, Bangladesh Gazette Extraordinary 2 June 2025),
  bdlaws upload `2025-06-17-10-04-01-Ordinance-No.-28-of-2025.pdf`, Internet Archive copy 20260306182325
  (`bd/law/ord28_2025.pdf`, sha256 6fa18894...); its text layer is a legacy font, so read by Bengali OCR
  (`tools/ocrb.sh`, tessdata_best ben) and every number used here checked on the page image (pp. 102, 105).
  s. 136 (1): for "২০২৬ সালের ১ জুলাই তারিখে আরব্ধ করবর্ষের" (the assessment year beginning 1 July 2026, i.e. income
  year July 2025 - June 2026) tax is charged at Schedule 2 Part 1 (তফসিল-২ প্রথম অংশ); s. 136 (5) surcharge Schedule 2
  Parts 2-3. s. 134 (7): Income Tax Act 2023 Sixth Schedule Part 1 para (27) "৪ (চার) লক্ষ ৫০ (পঞ্চাশ) হাজার" ->
  "৫ (পাঁচ) লক্ষ".
* Income Tax Act 2023 (আয়কর আইন, ২০২৩, Act No. 12 of 2023), bdlaws act-1429 as archived (Internet Archive): s. 78
  (2026-02-10 copy, with its Finance Ordinance 2025 s. 58 footnote "যাহা 2025 সনের 1 জুলাই হইতে কার্যকর"), s. 32
  (2026-01-14), s. 331 (2025-11-12); Sixth Schedule para (27) wording in the archived schedule PDF.
* **Finance Act 2026 (অর্থ আইন, ২০২৬, Act No. 96 of 2026, Bangladesh Gazette Extraordinary 30 June 2026; nbr.gov.bd
  `uploads/acts/Finance_Act_2026.pdf`, `bd/law/w4/fa2026.pdf`, sha256 in SHA256SUMS; legacy-font text layer, read by
  Bengali OCR and the rate page checked as an image, gazette p. 20424; round W4).** s. 1 (2): in force 1 July 2026.
  s. 160 (1): "২০২৬-২০২৭ হইতে ২০৩০-২০৩১ করবর্ষের জন্য কোনো কর নির্ধারণের ক্ষেত্রে এই আইনের তফসিল-২ এর প্রথম অংশে
  নির্দিষ্ট করহার অনুযায়ী আয়কর ধার্য হইবে". Tax year 2026-27 is the tax year that FO 2025 s. 136 called "২০২৬ সালের
  ১ জুলাই তারিখে আরব্ধ করবর্ষ" (income year 2025-26), so the later Act's Schedule 2 Part 1 para (ক) ("২০২৬-২০২৭ এবং
  ২০২৭-২০২৮ করবর্ষের জন্য করহার") governs it: "৪,০০,০০০ টাকা পর্যন্ত শূন্য; পরবর্তী ৩,০০,০০০ ১০%; পরবর্তী ৪,০০,০০০ ১৫%;
  পরবর্তী ৫,০০,০০০ ২০%; পরবর্তী ২০,০০,০০০ ২৫%; অবশিষ্ট ৩০%"; provisos (ক) women and 65+ ৪,৫০,০০০, (খ) third gender
  and disabled ৫,২৫,০০০, (গ) war-wounded freedom fighters and July warriors ৫,৫০,০০০, (ঘ) + ৫০,০০০ per disabled child,
  (চ) minimum tax ৫,০০০ (new taxpayers ১,০০০); Part 2 surcharge as in FO 2025 (page image p. 20430). Until W4 the model
  used FO 2025 Schedule 2 (৩,৭৫,০০০ / ৪,২৫,০০০ / ৫,০০,০০০ / ৫,২৫,০০০), which FA 2026 replaced for this tax year.
  FA 2026 s. 61 (s. 78 rebate: 0.10 and 7.50 lakh) is an amendment of the Act in force from 1 July 2026; the model keeps
  FO 2025's s. 78 for income year 2025-26, as it applied FO 2025's own s. 78 change from 1 July 2025 (a reading).
* NBR, আয়কর পরিপত্র ২০২৫-২০২৬ (Income tax circular 2025-26, 21 August 2025; nbr.gov.bd, sha256 05fe0f02...): the
  Board's own reading of the same rates (official secondary; consistent).
-/

namespace BdTax
open TaxKernel

/-- s. 331: "টাকার কোনো ভগ্নাংশ 50 (পঞ্চাশ) পয়সা বা ততোধিক হইলে উহা 1 (এক) টাকা হিসাবে গণ্য হইবে". -/
def r331 : Rule := { mode := .halfUp }

/-- The band structure (FA 2026 Schedule 2 Part 1 para (ক) keeps the widths and rates and sets the first band to ৪,০০,০০০;
the FO 2025 text it replaced for tax year 2026-27, page image p. 102): "৩,৭৫,০০০টাকা পর্যন্ত শূন্য; পরবর্তী
৩,০০,০০০টাকা ১০%; পরবর্তী ৪,০০,০০০টাকা ১৫%; পরবর্তী ৫,০০,০০০টাকা ২০%; পরবর্তী ২০,০০,০০০টাকা ২৫%;
অবশিষ্ট টাকার উপর ৩০%". The band widths after the first band are fixed; the first band is the exempt limit `z`
(provisos (ক)-(ঘ) raise "করমুক্ত আয়ের সীমা", the tax-free income limit; read as widening the first band). -/
def schedFor (z : Int) : Schedule :=
  Schedule.ofList [(0, 0), (z, 1000), (z + 300000, 1500), (z + 700000, 2000), (z + 1200000, 2500), (z + 3200000, 3000)]
def sched : Schedule := schedFor 400000

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/-- Provisos (FA 2026 Schedule 2 Part 1 para (ক)): (ক) women and taxpayers aged 65 or over 4,50,000; (খ) third gender and
persons with disability 5,25,000; (গ) gazetted war-wounded freedom fighters and "July warriors" 5,50,000; (ঘ) + 50,000
for each disabled child (one parent). -/
def exemptLimit (age : Nat) (female thirdGenderOrDisabled warrior : Bool) (disabledChildren : Nat) : Int :=
  let base : Int := if warrior then 550000 else if thirdGenderOrDisabled then 525000
    else if female || age ≥ 65 then 450000 else 400000
  base + 50000 * disabledChildren

/-- Proviso: "মোট আয় করমুক্ত আয়ের সীমা অতিক্রম করিলে ন্যূনতম করের পরিমাণ হইবে ৫,০০০ (পাঁচ হাজার টাকা), তবে, নূতন
করদাতাগণের ক্ষেত্রে এইরূপ ন্যূনতম করের পরিমাণ হইবে ১,০০০". -/
def minTax (newTaxpayer : Bool) : Int := if newTaxpayer then 1000 else 5000

/-- Income Tax Act 2023 Sixth Schedule Part 1 para (27) as amended by FO 2025 s. 134 (7): exempt "চাকরি হইতে আয়
হিসাবে পরিগণিত আয়ের এক-তৃতীয়াংশ বা ৫ (পাঁচ) লক্ষ টাকা যাহা কম". -/
def salaryExempt (sal : Int) : Int := min (pos sal / 3) 500000

/-- s. 78: rebate the least of "(ক) 0.03 × 'ক'; (খ) 0.15 × 'খ'; (গ) 10 (দশ) লক্ষ টাকা"; 'ক' = total income less
exempt income, reduced-rate income, firm/AOP share income and final-settlement income; 'খ' = eligible investment
and expenditure under Sixth Schedule Part 3. -/
def rebate (incomeK investmentKh : Int) : Int :=
  min (min (divR .halfUp (300 * pos incomeK) BP) (divR .halfUp (1500 * pos investmentKh) BP)) 1000000

/-- Schedule 2 Part 2 para (ক) (page image p. 105): surcharge on the tax computed at the Part 1 rates, by net wealth
in the statement of assets and liabilities (s. 167): up to 4 crore nil; over 4 crore to 10 crore (or more than one
motor car in own name, or house property over 8,000 sq ft) 10 %; over 10 to 20 crore 20 %; over 20 to 50 crore
30 %; over 50 crore 35 %. -/
def surchargeRate (netWealth : Int) (cars : Nat) (bigHouse : Bool) : Int :=
  if netWealth > 500000000 then 3500 else if netWealth > 200000000 then 3000
  else if netWealth > 100000000 then 2000 else if netWealth > 40000000 || cars > 1 || bigHouse then 1000 else 0

/-- FA2026 Schedule2 Part2 paraক, Gazette20429–20430, AY2026–27 through2030–31:
"বা, স্বীয় নামে একের অধিক মোটর গাড়ি; বা, মোট ৮০০০ বর্গফুটের অধিক আয়তনের
গৃহ-সম্পত্তি ... ১০%". These are each individual's statement facts. Areas are
exact JSON decimals, not rounded currency. Source/hash/conditions:
global/owners/BD/WEALTH_SURCHARGE.md. -/
def surchargeCarsKey (i : Nat) : String := if i = 0 then "bdCars" else "bdCars2"
def surchargeAreaKey (i : Nat) : String :=
  if i = 0 then "bdHousePropertyAreaSqFt" else "bdHousePropertyAreaSqFt2"

def surchargeCarCount? (j : Lean.Json) : Option Nat :=
  match j with
  | .num n =>
    let d : Int := 10 ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % d == 0 then some (n.mantissa / d).toNat else none
  | _ => none

def surchargeCars (c : HouseholdLine) (i : Nat) : Nat :=
  (surchargeCarCount? (c.raw.getObjValD (surchargeCarsKey i))).getD 0

def surchargeBigHouse (c : HouseholdLine) (i : Nat) : Bool :=
  match c.raw.getObjVal? (surchargeAreaKey i) with
  | .ok (.num area) => decide (area.mantissa > 8000 * (10 : Int) ^ area.exponent)
  | _ => false

def surchargeFactsUnsupported (c : HouseholdLine) : List String :=
  (List.range c.adults.length).flatMap fun i =>
    let cars := surchargeCarsKey i
    let area := surchargeAreaKey i
    let carNotes := match c.raw.getObjVal? cars with
      | .error _ => []
      | .ok j => if (surchargeCarCount? j).isSome then [] else
        [cars ++ ": nonnegative integral own-name motor-car count required; car trigger not assessed"]
    let areaNotes := match c.raw.getObjVal? area with
      | .error _ => []
      | .ok (.num n) => if n.mantissa < 0 then
          [area ++ ": nonnegative individual house-property area required; property trigger not assessed"] else []
      | .ok _ => [area ++ ": numeric individual house-property area required; property trigger not assessed"]
    carNotes ++ areaNotes

/-- ITA2023 Sixth Schedule Part1(4), both original versions:
"সরকারি পেনশন তহবিল হইতে করদাতা কর্তৃক গৃহীত বা করদাতার বকেয়া পেনশন".
Only the declared government-fund portion already included in adult.pension
is excluded. Original July2025 p41/current August2026 p42, hashes and scope:
global/owners/BD/GOVERNMENT_PENSION.md. Other fund classes are not inferred. -/
def pensionInput (c : HouseholdLine) (i : Nat) (a : Adult) : Except String Int :=
  let rawAdult := ((TaxKernel.K.«adults».arr c.raw)[i]?).getD Lean.Json.null
  match rawAdult.getObjVal? TaxKernel.K.«bdGovernmentPension».name with
  | .error _ => .ok a.pension
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    if n.mantissa < 0 || n.mantissa % d != 0 || n.mantissa / d > pos a.pension then
      .error "bdGovernmentPension must be a nonnegative whole-BDT portion of pension; pension scope not assessed"
    else .ok (a.pension - n.mantissa / d)
  | .ok _ => .error "bdGovernmentPension must be a numeric whole-BDT portion of pension; pension scope not assessed"

def taxablePension (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  match pensionInput c i a with
  | .ok amount => amount
  | .error _ => 0

def pensionFactsUnsupported (c : HouseholdLine) : List String :=
  c.adults.zipIdx.flatMap fun (a, i) =>
    match pensionInput c i a with
    | .error why => [s!"pension, adult {i + 1}: {why}; wages and other income remain assessed"]
    | .ok amount => if amount > 0 then
        [s!"pension, adult {i + 1}: remaining receipts use ordinary employment treatment; other fund and gratuity exclusions not modelled"] else []

/- The cumulative tax at the top of each band (statute's bands summed). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax r331 700000 = 30000 ∧ sched.tax r331 1100000 = 90000 ∧ sched.tax r331 1600000 = 190000 ∧
  sched.tax r331 3600000 = 690000

structure PersonOut where
  ti : Int
  taxRates : Int
  reb : Int
  tax : Int
  surcharge : Int
  limit : Int

/-- ITA2023 s70(2), table items1/2, both keys:
"কেবল মূলধনি আয়ের সহিত সমন্বয় করা যাইবে" and
"কেবল ব্যবসা হইতে আয়ের সহিত সমন্বয় করা যাইবে".
FA2026 s56 adds "বা পেশা" to the business head; neither permits an offset
against employment or another head. Apply the restriction to the supplied
net business and capital amounts, without calculating a carry-forward balance.
Official Gazette22June2023 p8151; FA2026 Gazette30June2026 p20356.
URLs, version chain, hashes and conditions: owners/BD/LOSS_SCOPE.md. -/
def lossFactsUnsupported (c : HouseholdLine) : List String :=
  if c.capitalGains < 0 || c.adults.any (fun a => a.selfEmployment < 0) then
    ["ITA2023 s70(2): negative net business or capital income is not offset against other income heads; source-specific loss eligibility and carry-forward balances are not modelled"]
  else []

/-- National ITA2023 s66(d), FA2024 s28(b), effective 1 July 2024:
"যেকোনো দান, অনুদান বা উপহার, উহা যে নামেই অভিহিত হউক না কেন".
Ordinary unrelated gift receipts are other-source income of the named recipient,
after employment exemption, in both income years 2025-26 and 2026-27.
Official current consolidated s66, including amendment commencement footnotes:
https://bdlaws.minlaw.gov.bd/act-1429/section-51896.html
Held exchange/law/BD/bd_ita2023_s66_adj16.html, SHA256
5eff5c919d47c1d812f8e106d398e00f35389e156aa5355d35b32bc8fdb69cc5.
Family receipts and inheritance are outside this ordinary unrelated branch. -/
def receivedGiftIncome (c : HouseholdLine) (i : Nat) : Int :=
  sumInts ((TaxKernel.K.«transfers».arr c.raw).toList.map fun t =>
    -- ITA66(d): use the public recipient-record classification, including its defaults.
    let receipt := TaxKernel.Global.parseTransfer t
    if receipt.kind == .gift && receipt.relation == .unrelated &&
        receipt.person == i then pos receipt.value else 0)

/-- ITA2023 s38(1)(e), table item2: "অবাণিজ্যিক উদ্দেশ্যে ব্যবহৃত গৃহসম্পত্তি
২৫ % (পঁচিশ শতাংশ)" of gross rental value. National rule, both annual keys2025/2026;
FA2024s22 effective1July2024; FA2026s36 does not change this table.
Official consolidated https://bdlaws.minlaw.gov.bd/act-1429/section-51830.html,
held exchange/law/BD/bd_ita2023_s38_adj16.html SHA256
83da88d277d43c89592b227a9d86b2c46fd623ebd8ff0275a836d2bf7f6aae37.
Explicit household bdResidentialLettings[] records carry grossRent, person, owned,
fullYear and optional fullyLet. Their name denotes noncommercial residential use.
ITA38(1)(f): "গৃহসম্পত্তির আংশিক ভাড়া প্রদানের ক্ষেত্রে আংশিক ভাড়ার বিপরীতে
আনুপাতিক হারে খরচ অনুমোদনযোগ্য হইবে". Ordinary letting is the default;
fullyLet=false states the partial-property exception, whose apportionment is not
implemented here. Ownership and full-year scope remain explicit input facts.
ITA39(1): "কোনো সংবিধিবদ্ধ বিয়োজনের কোনো অংশ অব্যয়িত বলিয়া দাবি করিলে"
adds the portion claimed as unspent; it does not require a full-spending confirmation.
An absent allowanceFullySpent flag denotes no unspent claim. Explicit false supplies
no amount for that claim, so its adjustment remains unsupported at the gross base.
Official https://bdlaws.minlaw.gov.bd/act-1429/section-51831.html, read28Nov2026,
held jobs/ownbd/bd_ita2023_s39_20261128.html SHA256
a8d82ff1e2601f2d476734ab2a73c2dc93e3194da53ac33d8ea67d5a923a1f93.
FA2024s22 effective1July2024; FA2026s37 leaves39(1) unchanged: both keys2025/2026.
Canonical rentalIncome uses the model's net default; annualRentalIncome handles
an explicitly classified scalar gross receipt. Ordinary incomes[kind=rent] stay
net. Do not duplicate the same receipt in these fields and recipient records. Incomplete qualifying facts leave the record at gross,
with rental adjustments still identified as unsupported in the output. -/
/- ITA331: "প্রদেয় অর্থ বা প্রত্যর্পণের পরিমাণ নির্ধারণে" rounds the amount
payable/refundable, not an intermediate income allowance. Internal units of
1/1200 Taka retain thirds and quarters of paisa; numeric gross receipts retain
their fractions. Source28Nov2026, same rule as authentic English16Oct2025:
https://bdlaws.minlaw.gov.bd/act-1429/section-52275.html, SHA256
b320044314c229ac4b2718c60624d306f3118c7739f83001fcd3f6659a54c499.
Applies to both income-year keys2025/2026; no amendment footnote on current331. -/
def grossRentalUnits (r : Lean.Json) : Int :=
  match r.getObjVal? TaxKernel.K.«grossRent».name with
  | .ok (.num n) => pos (divR .halfUp (1200 * n.mantissa) ((10 : Int) ^ n.exponent))
  | _ => 1200 * pos (TaxKernel.K.«grossRent».int r 0)

def receivedResidentialRentUnits (c : HouseholdLine) (i : Nat) : Int :=
  sumInts ((TaxKernel.K.«bdResidentialLettings».arr c.raw).toList.map fun r =>
    let gross := grossRentalUnits r
    if (TaxKernel.K.«person».nat r 0) != i then 0 else
    if ["owned", "fullYear"].all (fun k => boolField r k false) &&
        TaxKernel.K.«fullyLet».bool r true && -- ITA38(1)(f): stated partial letting requires apportionment.
        TaxKernel.K.«allowanceFullySpent».bool r true then -- ITA39(1): claimed-unspent is the trigger.
      (3 * gross) / 4 -- s38(1)(e): preserve the statutory25% allowance fraction.
    else gross)

def receivedResidentialRent (c : HouseholdLine) (i : Nat) : Int :=
  divR .halfUp (receivedResidentialRentUnits c i) 1200

/-- ITA2023 s38(1)(e): "অবাণিজ্যিক উদ্দেশ্যে ব্যবহৃত গৃহসম্পত্তি
২৫ % (পঁচিশ শতাংশ)"; original source, hash and both-year scope above.
The scalar basis grossOwnedResidentialFullYear states an owned noncommercial
full-year ordinary letting with no unspent claim under s39(1). It is supported
for one or two adults, using the existing scalar allocation convention.
Explicit ownership amounts use recipient records instead.
The model's existing net basis remains the default for unclassified amounts. -/
def annualRentalIncome (c : HouseholdLine) : Int :=
  if c.adults.length >= 1 && c.adults.length <= 2 && c.rentalIncome >= 0 &&
      c.str? "bdRentalIncomeBasis" == some "grossOwnedResidentialFullYear" then
    divR .halfUp (3 * c.rentalIncome) 4 -- ITA38(1)(e): statutory25% rental allowance.
  else c.rentalIncome

/-- SixthScheduleI(27): "আয়ের এক-তৃতীয়াংশ বা ৫ (পাঁচ) লক্ষ টাকা যাহা কম".
Keep the one-third employment allowance and s38 rental allowance fractional
until tax is payable under s331. Other canonical income amounts remain in Taka. -/
def regularIncomeUnits (c : HouseholdLine) (i : Nat) (sal selfEmployment other : Int) : Int :=
  let salary := pos (1200 * sal - min (400 * pos sal) (1200 * 500000))
  let scalarAdjustment :=
    if c.adults.length >= 1 && c.adults.length <= 2 && c.rentalIncome >= 0 &&
        c.str? "bdRentalIncomeBasis" == some "grossOwnedResidentialFullYear" then
      -- ITA38(1)(e)/331: retain the allowance fraction for each scalar recipient.
      let remainder := 900 * c.rentalIncome - 1200 * annualRentalIncome c
      if c.adults.length == 1 then remainder
      else if i == 0 then half1 remainder else half2 remainder
    else 0
  salary + 1200 * (pos selfEmployment + other + receivedGiftIncome c i) +
    scalarAdjustment + receivedResidentialRentUnits c i

/-- ITA78: compare its three rebate limits before the final s331 rounding.
The existing year-specific investment rate and ceiling are supplied by caller. -/
def rebateTicks (incomeUnits investment investmentBp ceiling : Int) : Int :=
  min (min (300 * pos incomeUnits) (1200 * investmentBp * pos investment))
    (1200 * BP * ceiling)

/-- ITA2023 SeventhSchedule1(b), national, income years2025-26/2026-27:
"তালিকাভুক্ত কোম্পানির সিকিউরিটিজ লেনদেন হইতে অর্জিত মূলধনি আয়ের উপর
১৫% (পনেরো শতাংশ)". Official Bengali27Aug2026 PDFp55, raw SHA256
76e80c2dc0b0eb08938a464df97eb3eed7ddbfde011dd53b465a7c8277f3f95a;
English16Oct2025 PDFp279, SHA256
c3b3dc1e2a53d864f2763b4473c2b4a4dde75de12f2ada9d538f31ddeaeb7d51.
Source URLs, dates and conditions: ownbd/SOURCE_LISTED_RATE_20261128.md.
Reconcile ordinary resident owners' annual fiscal gains before separating them
from regular income. All holdings here satisfy SixthScheduleI(36) role conditions.
Mixed, unclassified or incomplete capital income retains the existing treatment.
The older verified single-recipient input is accepted only with one adult. -/
def classifiedListedGains (c : HouseholdLine) : List Int :=
  let rs := (TaxKernel.K.«bdListedShareGains».arr c.raw).toList
  let valid := fun r =>
    let p := TaxKernel.K.«person».int r (-1)
    p >= 0 && p < Int.ofNat c.adults.length &&
    TaxKernel.K.«annualNetGain».int r (-1) >= 0 &&
    TaxKernel.K.«resident».bool r false && TaxKernel.K.«listedCompanyShares».bool r false &&
    !TaxKernel.K.«sponsor».bool r true && !TaxKernel.K.«director».bool r true &&
    !TaxKernel.K.«placement».bool r true
  if !([2025,2026].contains c.year) || c.capitalGains <= 0 ||
      c.adults.isEmpty || c.adults.length > 2 then [] else
  if (c.raw.getObjVal? TaxKernel.K.«bdListedShareGains».name).isOk then
    if rs.isEmpty || !(rs.all valid) ||
        sumInts (rs.map fun r => TaxKernel.K.«annualNetGain».int r (-1)) != c.capitalGains then [] else
    (List.range c.adults.length).map fun i =>
      sumInts ((rs.filter fun r => TaxKernel.K.«person».int r (-1) == Int.ofNat i).map
        fun r => TaxKernel.K.«annualNetGain».int r (-1))
  else
    let fs := ["bdListedGainPerson36Verified", "bdListedGainSecurities36Verified",
      "bdListedGainRoles36Verified", "bdListedGainFiscalAmountVerified",
      "bdListedGainAnnualAggregateVerified", "bdListedGainOnlyCapitalIncomeVerified",
      "bdListedGainIncludedInCapitalGains", "bdListedGainNoPriorExemption",
      "bdListedGainOrdinaryLiabilityVerified"]
    if c.adults.length == 1 && fs.all (fun k => boolField c.raw k false) &&
        TaxKernel.K.«bdListedGainAnnualAmount».int c.raw (-1) == c.capitalGains then
      [c.capitalGains] else []

/-- SixthScheduleI(36): "অনধিক ৫০ (পঞ্চাশ) লক্ষ টাকার কোনো মূলধনি আয়".
Tk5000000 is the limit on each eligible recipient's annual gain, both years;
an annual gain above that limit is taxable under SeventhSchedule1(b). -/
def taxableListedGain (c : HouseholdLine) (i : Nat) : Int :=
  let gain := ((classifiedListedGains c)[i]?).getD 0
  if gain <= 5000000 then 0 else gain

/-- FA2026s158(b)/ITA SeventhSchedule2(a):
"স্বাভাবিক ব্যক্তি কর্তৃক অর্জিত লভ্যাংশের উপর ১৫% (পনেরো শতাংশ)".
FA2026s160(1)-(2) governs annual assessment from AY2026-27 (income key2025);
its s160(3) separately dates source collection from income year1July2026.
Official Gazette30June2026 pp20406-20407 (PDF124-125), SHA256
3063c8b4958d611e8bcaef4557b606167f3b38048ada4ccfa341d1207ab19f11,
https://nbr.gov.bd/uploads/acts/Finance_Act_2026.pdf.
The same individual dividend15% rate applies in both annual model keys. -/
def person (c : HouseholdLine) (i : Nat) (a : Adult) (other investment dividend : Int) : PersonOut :=
  let female := (c.str? (if i = 0 then "bdSex1" else "bdSex2")) == some "female"
  let flagB (k : String) := (c.bool? k).getD false
  let lim := exemptLimit a.age female (flagB (if i = 0 then "bdDisabled1" else "bdDisabled2"))
    (flagB (if i = 0 then "bdWarrior1" else "bdWarrior2"))
    (if i = 0 then ((c.int? "bdDisabledChildren").getD 0).toNat else 0)
  let sal := a.wages + taxablePension c i a
  let regularUnits := regularIncomeUnits c i sal a.selfEmployment other
  let regularTi := divR .halfUp regularUnits 1200 -- display only; no intermediate tax-base rounding.
  let dividend := pos dividend
  let listedGain := taxableListedGain c i -- SeventhSchedule1(b), SixthScheduleI(36).
  let tiUnits := regularUnits + 1200 * (dividend + listedGain)
  let ti := divR .halfUp tiUnits 1200
  let taxTicks := ((schedFor lim).mapLo (fun x => 1200 * x)).ticks regularUnits +
    1200 * 1500 * (dividend + listedGain) -- SeventhSchedule1(b)/2(a): ১৫% each.
  let deductionTicks := min taxTicks (rebateTicks regularUnits investment 1500 1000000)
  let afterRebTicks := taxTicks - deductionTicks
  let dueTicks := if tiUnits > 1200 * lim then
    max afterRebTicks (1200 * BP * minTax (flagB "bdNewTaxpayer")) else afterRebTicks
  let t := divR .halfUp taxTicks (1200 * BP)
  let reb := divR .halfUp deductionTicks (1200 * BP)
  let tax := divR .halfUp dueTicks (1200 * BP) -- ITA331: round final amount payable.
  let nw := if i = 0 then (c.int? "bdNetWealth").getD 0 else (c.int? "bdNetWealth2").getD 0
  let cars := surchargeCars c i
  let sur := divR .halfUp (surchargeRate nw cars (surchargeBigHouse c i) * t) BP
  { ti, taxRates := t, reb, tax, surcharge := sur, limit := lim }

def compute (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let rs := (c.adults.zip (List.range n)).map fun (a, i) =>
    person c i a (share (c.interest + annualRentalIncome c + pos c.capitalGains -
      sumInts (classifiedListedGains c)) i)
      (if i = 0 then c.pensionContributions + max 0 c.charitable else 0) /- 2 Dec 2026: ITA 2023 s. 78 with Sixth Schedule Part 3: donations to the listed funds and institutions are eligible amounts of the rebate, like the investments -/ (share c.dividends i)
  let s (f : PersonOut → Int) := sumInts (rs.map f)
  Out.make c "BD" "BDT" (s (·.tax))
    (surtaxes := [("netWealthSurcharge", s (·.surcharge))])
    (detail := [Out.d "taxableIncome" (s (·.ti)), Out.d "taxBeforeRebate" (s (·.taxRates)), Out.d "rebate78" (s (·.reb)),
      Out.dStr "exemptLimit" (String.intercalate "," (rs.map fun r => toString r.limit))])
    (unsupported := ["interest, rent and unclassified gains use regular rates; natural-person dividends and reconciled ordinary resident listed-company share gains use SeventhSchedule2(a)/1(b)15%, with SixthScheduleI(36) qualifying annual gains up to50lakh excluded; other capital-gain treatment and rental-income adjustments and source-tax minimum or final liability under the applicable period of s. 163 are not modelled",
      "owned full-year bdResidentialLettings use the ordinary s38(1)(e) allowance when fullyLet and allowanceFullySpent are absent; fullyLet=false or allowanceFullySpent=false requires partial-property or unspent-claim amounts and remains unsupported at gross",
      "rentalIncome defaults to net; bdRentalIncomeBasis=grossOwnedResidentialFullYear states owned ordinary full-year noncommercial gross rent with no unspent claim and applies s38(1)(e)25%; one or two adults use the existing scalar allocation convention; explicit ownership amounts use recipient records",
      "ITA331 rounds final annual tax payable; employment and numeric gross-rental allowance fractions are retained through the calculation; displayed components are rounded separately",
      "pensionContributions read as the eligible investment 'খ' of s. 78 (Sixth Schedule Part 3 limits not applied)",
      "no statutory employee social contribution modelled (none located; not searched further)",
      "environmental surcharge is separate from PIT: global vehicle assets support annual assessment; registration/fitness collections and prior-year arrears not modelled"] ++ surchargeFactsUnsupported c ++ pensionFactsUnsupported c ++ lossFactsUnsupported c)

def country : Country :=
  { code := "BD", name := "Bangladesh (income year 2025-26, AY 2026-27)", currency := "BDT", year := "2025-26",
    compute := compute }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- The minimum-tax notch: one taka of total income above the exempt limit costs 5,000 taka. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let t := sched.tax r331 400001; max t (minTax false)) - sched.tax r331 400000 = 5000
/- The minimum tax binds until the 10 % band yields 5,000: up to 450,000 of total income. -/
#guard sched.tax r331 450000 = 5000

end BdTax
