import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `SgTax/Basic.lean` by y2026/tools/pit_copy.py (namespace SgTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Singapore: income tax of resident individuals, Year of Assessment 2026 (income year 2025), and CPF

Access tier B. The Income Tax Act 1947 and the CPF Act are published on Singapore Statutes Online, which answers 403
to scripts (not bypassed; the Internet Archive copies were offline on 2026-11-20), and Global law's Singapore corpus is
empty. Every amount is therefore IRAS's or the CPF Board's own published table (official secondary; pages saved in
`sg/law/`, sha256 in `SHA256SUMS`, fetched 2026-11-20):
* IRAS "Individual Income Tax rates" (iras_rates.html), "From YA 2024 onwards": "First $20,000 0 ... Next $10,000 2 ...
  Next $10,000 3.50 ... Next $40,000 7 ... Next $40,000 11.5 ... 15 ... 18 ... 19 ... 19.5 ... 20 ... Next $180,000 22
  ... Next $500,000 23 ... In excess of $1,000,000 24"; cumulative column 200 / 550 / 3,350 / 7,950 / 13,950 / 21,150 /
  28,750 / 36,550 / 44,550 / 84,150 / 199,150 (checked by `#guard`). Rebates are listed for YA 2025 (60 %, max $200)
  and YA 2024 only: none for YA 2026.
* IRAS "Tax reliefs" (iras_tax_reliefs.html): "A personal income tax relief cap of $80,000 applies to the total amount
  of all tax reliefs claimed for each Year of Assessment".
* Earned Income Relief (iras_eir.html): age at 31 Dec of the previous year "Below 55 $1,000; 55 to 59 $6,000; 60 and
  above $8,000"; "capped at the amount of taxable earned income".
* CPF Relief (iras_cpfrelief.html): "capped by the amount of compulsory employee CPF contributions"; OW ceiling
  "1 Jan to 31 Dec 2025 $7,400" a month; example "Mr Lim is 40 years old. His compulsory employee CPF contribution rate
  is 20%" (2025).
* Spouse Relief (iras_spouse.html): $2,000 if the spouse "did not have an annual income of more than $8,000 in year
  2025"; annual income includes "tax-exempt income (e.g. bank interest, dividends and pensions)".
* Qualifying Child Relief (iras_qcr.html): "$4,000 per child" for a child below 16 (or a full-time student) with income
  not over $8,000; may be shared between the parents.
* CPF Board, "CPF Contribution Rate Table from 1 January 2026" (cpf_rates_2026.pdf, Table 1;
  CPF Act 1953 First Schedule): employee's share above $750 "[20% (OW)]" (55 & below),
  "[18% (OW)]" (above 55 - 60), "[12.5% (OW)]" (above 60 - 65), "[7.5% (OW)]" (above 65 - 70),
  "[5% (OW)]" (above 70); $500 to $750 "0.6 / 0.54 / 0.375 / 0.225 / 0.15 (TW - $500)";
  "OW: Ordinary Wages (capped at OW ceiling of $8,000)"; maxima $1,600 / $1,440 / $1,000 / $600 / $400;
  "employee’s share of CPF contribution (rounded down to the nearest dollar)".
  Held official table SHA256 7ab21a34bd830be773b5bf39020f590d61e744fb7df6c91922352cef82789496.
Unit: separate assessment of spouses. Wages are ordinary wages paid evenly over 12 months (no additional wages).
-/

namespace SgTax26
open TaxKernel

/-- Resident rates from YA 2024 (IRAS table). -/
def sched : Schedule := Schedule.ofList [(0, 0), (20000, 200), (30000, 350), (40000, 700), (80000, 1150),
  (120000, 1500), (160000, 1800), (200000, 1900), (240000, 1950), (280000, 2000), (320000, 2200),
  (500000, 2300), (1000000, 2400)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/- IRAS's printed "Gross Tax Payable" column equals the band sums (in cents of tax ticks: dollars x BP). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [(30000, 200), (40000, 550), (80000, 3350), (120000, 7950), (160000, 13950), (200000, 21150),
  (240000, 28750), (280000, 36550), (320000, 44550), (500000, 84150), (1000000, 199150)].all
  fun (t, base) => sched.ticks t = base * BP

def reliefCap : Int := 80000
def eirMax (age : Nat) : Int := if age < 55 then 1000 else if age < 60 then 6000 else 8000
def qcrPerChild : Int := 4000
def spouseRelief : Int := 2000
def spouseIncomeLimit : Int := 8000
-- Y2026: CPF table from 1 Jan 2026: "OW: Ordinary Wages (capped at OW ceiling of $8,000)"
def owCeiling : Int := 8000

/-- CPF 2026 Table 1 age bands (employee's age; "55 & below", "Above 55 - 60", ...): (employee rate on OW above
$750, phase-in factor on TW - $500 from $500 to $750), both in basis points. -/
-- Y2026: above 55-60 [18% (OW)], 0.54 (TW - $500); above 60-65 [12.5% (OW)], 0.375 (TW - $500)
def cpfBand (age : Nat) : Int × Int :=
  if age ≤ 55 then (2000, 6000) else if age ≤ 60 then (1800, 5400) else if age ≤ 65 then (1250, 3750)
  else if age ≤ 70 then (750, 2250) else (500, 1500)

/-- Employee CPF for one month of ordinary wages (2026 table). -/
def cpfMonthlyAt (age : Nat) (m : Int) : Int :=
  let (r, f) := cpfBand age
  if m ≤ 500 then 0
  else if m ≤ 750 then divR .down (f * (m - 500)) BP
  else divR .down (r * min m owCeiling) BP

def cpfMonthly (m : Int) : Int := cpfMonthlyAt 40 m

-- CPF Act 1953 First Schedule; CPF Board Table 1 from 1 January 2026: "for the calendar month";
-- "employee’s share of CPF contribution (rounded down to the nearest dollar)".
-- https://www.cpf.gov.sg/content/dam/web/employer/employer-obligations/documents/CPFcontributionratesfrom1Jan2026.pdf
-- Held official PDF SHA-256 7ab21a34bd830be773b5bf39020f590d61e744fb7df6c91922352cef82789496. Wages are twelve equal monthly amounts.
def cpfAnnual (age : Nat) (wages : Int) : Int :=
  let (r, f) := cpfBand age
  if wages ≤ 12 * 500 then 0
  else if wages ≤ 12 * 750 then 12 * divR .down (f * (wages - 12 * 500)) (12 * BP)
  else 12 * divR .down (r * min wages (12 * owCeiling)) (12 * BP)

/-- CPF Act 1953 First Schedule; CPF Board Table 1 from 1 January 2026,
held world/B03-asia-east-se/sg/law/cpf_rates_2026.pdf,
SHA256 7ab21a34bd830be773b5bf39020f590d61e744fb7df6c91922352cef82789496, official URL
https://www.cpf.gov.sg/content/dam/web/employer/employer-obligations/documents/CPFcontributionratesfrom1Jan2026.pdf.
"Employer’s share = Total contribution - Employee’s share"; total is
"rounded to the nearest dollar" (50 cents rounds up), employee share down.
Table 1: citizens/third-year PRs, private-sector/non-pensionable employees;
ordinary wages paid evenly over twelve months, the same basis as cpfAnnual.
Employer base percentages by age: "17%", "16%", "12.5%", "9%", "7.5%".
From $500 to $750 the employee phase-in is added BEFORE total rounding.
Above $750 total percentages are the employer base plus cpfBand's employee rate.
The year's published OW ceiling is owCeiling; additional wages are not modelled. -/
def employerCpfAnnual (age : Nat) (wages : Int) : Int :=
  let (employeeRate, phaseIn) := cpfBand age
  let employerRate := if age ≤ 55 then 1700 else if age ≤ 60 then 1600
    else if age ≤ 65 then 1250 else if age ≤ 70 then 900 else 750
  let numerator := if wages ≤ 12 * 50 then 0
    else if wages ≤ 12 * 500 then employerRate * wages
    else if wages ≤ 12 * 750 then employerRate * wages + phaseIn * (wages - 12 * 500)
    else (employerRate + employeeRate) * min wages (12 * owCeiling)
  let total := 12 * divR .down (numerator + 6 * BP) (12 * BP)
  pos (total - cpfAnnual age wages)

/-- CPF Act 1953 First Schedule; CPF Board, How much CPF contributions
to pay, updated 19 October 2026, held owners/SG/cpf_employer_20261126.html,
SHA256 496f5486dd5a841366e9c63147027835362a654fd2f2e5bacdf90fd6b60d6e84,
https://www.cpf.gov.sg/employer/employer-obligations/how-much-cpf-contributions-to-pay:
"New contribution rates apply from the first day of the month after the
employee’s 55th, 60th, 65th or 70th birthday." Both year tables have these bands.
cpfBirthYear/cpfBirthMonth (adult) and cpfContributionMonth (household)
are factual birth and payment dates within this model's contribution year.
The birth year distinguishes a birthday this year from one passed last year;
whole-year age alone does not determine the birthday boundary. The existing annual
calculation annualises twelve equal ordinary-wage months at this snapshot rate;
it does not simulate a calendar-year birthday transition. -/
def cpfTimingKnown (c : HouseholdLine) (i : Nat) : Bool :=
  let birth := intField ((arrField c.raw TaxKernel.K.«adults».name).getD i Lean.Json.null) "cpfBirthMonth"
  let birthYear := intField ((arrField c.raw TaxKernel.K.«adults».name).getD i Lean.Json.null) "cpfBirthYear"
  let paid := intField c.raw TaxKernel.K.«cpfContributionMonth».name
  -- CPF Act First Schedule: a birthday before this year resolves the contribution band.
  boolField ((arrField c.raw TaxKernel.K.«adults».name).getD i Lean.Json.null) "sgAgeAttainedBeforeYear" ||
  decide (1 ≤ birth ∧ birth ≤ 12 ∧ 1 ≤ paid ∧ paid ≤ 12 ∧ 0 < birthYear ∧ birthYear ≤ 2026)

def cpfAgeForMonth (c : HouseholdLine) (i : Nat) (a : Adult) : Nat :=
  let birth := intField ((arrField c.raw TaxKernel.K.«adults».name).getD i Lean.Json.null) "cpfBirthMonth"
  let birthYear := intField ((arrField c.raw TaxKernel.K.«adults».name).getD i Lean.Json.null) "cpfBirthYear"
  let paid := intField c.raw TaxKernel.K.«cpfContributionMonth».name
  -- CPF Act First Schedule; CPF Board 19 Oct 2026: "from the first day of the month after"
  -- the 55th, 60th, 65th or 70th birthday. A birthday before January uses the next band.
  if boolField ((arrField c.raw TaxKernel.K.«adults».name).getD i Lean.Json.null) "sgAgeAttainedBeforeYear" then
    a.age + 1
  else if cpfTimingKnown c i then
    let birthdayAge := (2026 - birthYear).toNat
    if birth < paid then birthdayAge + 1 else birthdayAge
  else a.age

/-- ITA 1947 s.10B(1)(a), despite s.13(1)(j): employer contributions
"which is not obligatory under that Act" are "income accruing to the employee".
Held SSO version 1-14 Nov 2024, https://sso.agc.gov.sg/Act/ITA1947,
SHA256 6551e0c0ef0d4c33ae4053693fa5b33d0088195dd3894d94c8062d262c017c98.
IRAS Central Provident Fund (CPF) Contributions, updated 15 October 2026,
https://www.iras.gov.sg/taxes/individual-income-tax/employers/understanding-the-tax-treatment/central-provident-fund-(cpf)-contributions,
SHA256 087b2a9f53aec74fb95cb10c5468e3ae6bd4d1e0c3d1d6df3957fc9781c6fbf7:
"Compulsory CPF contributions by employers is not taxable while voluntary CPF
contributions are taxable." Both year keys; current ordinary domestic contributions,
net of refunds, excluding special medical/overseas contribution arrangements.
The entered amount is total employer CPF paid; the existing ordinary-wage model
computes its compulsory share. It is separate from cash CPF wages. -/
def employerCpfTaxable (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  let j := (arrField c.raw TaxKernel.K.«adults».name).getD i Lean.Json.null
  let paid := pos (intField j TaxKernel.K.«employerPensionContribution».name)
  let compulsory := if boolField j TaxKernel.K.«foreigner».name then 0
    else employerCpfAnnual (cpfAgeForMonth c i a) a.wages
  pos (paid - compulsory)

/-- One resident: tax on chargeable income after reliefs (capped at $80,000). -/
def personTax (assessable reliefs : Int) : Int := sched.tax Rule.unitDown (pos (assessable - min reliefs reliefCap))

/-- Band edges of `sched` (chargeable income). -/
def schedEdges : List Int := [20000, 30000, 40000, 80000, 120000, 160000, 200000, 240000, 280000, 320000, 500000, 1000000]

/-- The QCR given to the first of two adults (the second gets `q - r`): the split with the lowest total tax. Each
adult's tax is convex and piecewise linear in its relief, so the optimum is at 0, `q`, or a point where one adult's
chargeable income reaches a band edge or its reliefs reach the $80,000 cap; ties keep `dflt` (the earlier rule: the
higher earner claims all). -/
def bestQcrSplit (x0 b0 x1 b1 q dflt : Int) : Int :=
  let tot (r : Int) : Int := personTax x0 (b0 + r) + personTax x1 (b1 + (q - r))
  let cands : List Int := [0, q, reliefCap - b0, q - (reliefCap - b1)] ++
    schedEdges.map (fun e => x0 - b0 - e) ++ schedEdges.map (fun e => q - (x1 - b1 - e))
  (cands.map (fun r => max 0 (min q r))).foldl (fun best r => if tot r < tot best then r else best) dflt

/-- ITA 1947 s. 10(1)(d), "dividends, interest or discounts"; IRAS Interest
page updated 15 October 2026, held owners/SG/iras_interest_20261126.html,
SHA256 f76ae44f0e4243bca12d548b4906b2f5f7b0790806c6d59d0c2e4d825be5ebb2:
"Loans to companies, persons, etc." are taxable. "Deposits with approved banks
in Singapore" and licensed finance companies are exempt. Debt securities are
exempt except partnership ownership or trading inventory. Foreign company or
business interest is exempt except partnership income; a Singapore branch is
Singapore-sourced. interestSource and the exception fields state these facts. -/
def classifiedInterest (c : HouseholdLine) : Option Int :=
  let amount := pos c.interest
  let partnership := boolField c.raw TaxKernel.K.«interestOwnedByPartnership».name
  let source := match c.raw.getObjVal? TaxKernel.K.«interestSource».name with
    | .ok (.str value) => value
    | _ => ""
  match source with
  | "domesticLoan" | "nonApprovedBankSingapore" | "unlicensedFinanceCompanySingapore"
    | "pawnshopSingapore" => some amount
  | "approvedBankSingapore" | "licensedFinanceCompanySingapore" => some 0
  | "debtSecurity" =>
    some (if partnership || boolField c.raw TaxKernel.K.«interestTradingInventory».name then amount else 0)
  | "foreignCompany" | "foreignBusiness" =>
    some (if partnership || boolField c.raw TaxKernel.K.«interestPaidBySingaporeBranch».name then amount else 0)
  | _ => if amount == 0 then some 0 else none

/-- MediSave contribution of a self-employed person (2 Dec 2026). Central Provident Fund Board,
«Table 1: MediSave Contribution Rates for SEPs (Non-Pensioners) – Applicable for 2026»
(cpf.gov.sg, MARates2026.pdf): by «Age as at 1 January» and «Net Trade Income»:
«Above $6,000 to $12,000» 4.00 % / 4.50 % / 5.00 % / 5.25 % (below 35, 35 to below 45, 45 to below 50,
50 and above); «Above $12,000 to $18,000» phased in by «[480+0.1600(NTI-12000)]» /
«[540+0.1800(NTI-12000)]» / «[600+0.2000(NTI-12000)]» / «[630+0.2100(NTI-12000)]»;
«Above $18,000» 8.00 % «(Maximum $7,680)» / 9.00 % «(Maximum $8,640)» / 10.00 % «(Maximum $9,600)» /
10.50 % «(Maximum $10,080)». With r the full rate, the three bands are r/2 of the income,
r (2 NTI - 18,000) and r of the income up to 96,000. `selfEmployment` is read as the net trade income
of the year; whole dollars. The pensioner table (Table 2) is not applied. -/
def medisave26 (age nti : Int) : Int :=
  let r : Int := if age < 35 then 800 else if age < 45 then 900 else if age < 50 then 1000 else 1050
  if nti ≤ 6000 then 0
  else if nti ≤ 12000 then divR .halfUp (r * nti) (2 * BP)
  else if nti ≤ 18000 then divR .halfUp (r * (2 * nti - 18000)) BP
  else divR .halfUp (r * min nti 96000) BP

def out (c : HouseholdLine) : Out :=
  let n : Int := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let idx := List.range c.adults.length
  let earned (a : Adult) : Int := pos a.wages + pos a.selfEmployment
  -- ITA 1947 ss. 39(2)(o), 10G: optional SRS relief and taxable withdrawal are separate from wages;
  -- IRAS, SRS contributions and tax relief, retrieved 27 Nov 2026, SHA-256 8488406f281ae8739fc642704fbf13ec3b3cdf2327a0f8f5b00faf7f6f5f8da6.
  let srsField (i : Nat) (key : String) : Int :=
    intField ((arrField c.raw TaxKernel.K.«adults».name).getD i Lean.Json.null) key
  -- ITA 1947 s. 10(2)(cb)(i): employer-paid rent is employment income, separate
  -- from cash wages. CPF Board classifies non-cash benefits outside contribution wages.
  -- Held SSO version in force 1–14 Nov 2024, SHA-256 6551e0c0ef0d4c33ae4053693fa5b33d0088195dd3894d94c8062d262c017c98.
  -- CPF Board, What constitutes wages for CPF contributions (held 26 Nov 2026),
  -- SHA-256 4023b77d7ab55850c22c201c60f306144b294abe66b836756949cc81c17560db.
  -- ITA s.10(2)(cb)(i); IRAS Accommodation and Related Benefits, 30 July 2026,
  -- "From YA 2020": actual employer rent, less employee rent and individual share.
  -- https://www.iras.gov.sg/taxes/individual-income-tax/employers/understanding-the-tax-treatment/accommodation-and-related-benefits
  -- SHA256 54d5467273ab73c72d4bb91ba65e0d6385ddc53dcd9532e5917fd43cf9534c81.
  -- Raw employerHousingValue is the individual net taxable benefit; a supplied
  -- derived housingTaxableBenefit takes precedence, including an explicit zero.
  let housingBenefit (i : Nat) : Int := pos (intField
    ((arrField c.raw TaxKernel.K.«adults».name).getD i Lean.Json.null) "housingTaxableBenefit"
    (srsField i "employerHousingValue"))
  -- ITA 1947 s. 10(6): vested employment-share value is taxable employment income.
  -- s. 39(2)(g): only contributions "paid, made or suffered" qualify for CPF relief.
  -- CPF Act 1953 s. 2 and CPF Board wages guidance (6 Oct 2026): wages are
  -- "remuneration in money"; "Benefit in kind" is not a wage payment.
  -- Held official CPF page SHA256 4023b77d7ab55850c22c201c60f306144b294abe66b836756949cc81c17560db,
  -- owners/SG/cpf_wages_20261126.html; held ITA SHA256 6551e0c0ef0d4c33ae4053693fa5b33d0088195dd3894d94c8062d262c017c98.
  -- ITA 1947 s.10(6): employment-share gains "deemed to be income chargeable to
  -- tax under subsection (1)(b)". Held SSO 1-14 Nov 2024, applies to 2025/2026;
  -- https://sso.agc.gov.sg/Act/ITA1947, SHA256
  -- 6551e0c0ef0d4c33ae4053693fa5b33d0088195dd3894d94c8062d262c017c98.
  -- employeeShareBenefit supplies the already-valued taxable vested noncash gain;
  -- valuation, grant date and restriction expiry are input facts, not inferred here.
  -- CPF wages remain cash remuneration; an explicit derived amount takes precedence.
  let shareBenefit (i : Nat) : Int := pos (intField
    ((arrField c.raw TaxKernel.K.«adults».name).getD i Lean.Json.null) "employeeShareTaxableBenefit"
    (srsField i "employeeShareBenefit"))
  -- ITA 1947 s. 10(1)(e): "any pension, charge or annuity" is income.
  -- s. 13(1)(j),(ja),(x) exempts CPF sums, qualifying approved-fund pre-1993
  -- portions, and resident government pensions; the exception facts are inputs.
  -- Held SSO 1–14 Nov 2024 SHA-256 6551e0c0ef0d4c33ae4053693fa5b33d0088195dd3894d94c8062d262c017c98.
  -- IRAS Pension guidance (held 27 Nov 2026) confirms post-1992 approved-fund
  -- payments taxable; SHA-256 4f41c6dc1351d056de5605a8121c4a48c4481d8ee0b8e559accaf44468d276d3.
  -- ITA s.43(1)(b)(ii): "for the year of assessment 2024 and subsequent years"
  -- "tax at the rate of 24% on every dollar" for individuals not resident.
  -- Applies to both income-year keys 2025/2026; SSO URL https://sso.agc.gov.sg/Act/ITA1947,
  -- held consolidation 1-14 Nov 2024, SHA256 6551e0c0ef0d4c33ae4053693fa5b33d0088195dd3894d94c8062d262c017c98.
  let nonResident (i : Nat) : Bool :=
    match ((arrField c.raw TaxKernel.K.«adults».name).getD i Lean.Json.null).getObjVal? TaxKernel.K.«taxResident».name with
    | .ok (.bool false) => true
    | _ => false
  let taxablePension (i : Nat) (a : Adult) : Int :=
    let j := (arrField c.raw TaxKernel.K.«adults».name).getD i Lean.Json.null
    let n := pos a.pension
    -- s.13(1)(x): government pension exemption requires "a person resident in Singapore".
    -- CPF s.13(1)(j) and qualified fund s.13(1)(ja) remain separate exemptions.
    let exempt := if (boolField j TaxKernel.K.«pensionGovernment».name && !nonResident i) || boolField j TaxKernel.K.«pensionCpf».name then n
      else if boolField j TaxKernel.K.«pensionApprovedPre1993Qualified».name then
        min n (pos (intField j TaxKernel.K.«pensionExemptPre1993Portion».name)) else 0
    n - exempt
  -- IRAS, Earned Income Relief (fetched 27 Nov 2026): "taxable earned income"
  -- includes employment and pension income; held SHA-256 2c8cdeb20e92d9257188c74a90cd0432d935e0a7804c5a7c97693bfeb355b154.
  let earnedForRelief (i : Nat) (a : Adult) : Int := earned a + housingBenefit i + shareBenefit i + employerCpfTaxable c i a + (if nonResident i then 0 else taxablePension i a)
  -- CPF Board, How much CPF contributions to pay (19 Oct 2026): "CPF contributions
  -- are payable to employees who are Singapore Citizens and Singapore Permanent Residents".
  -- Held official page SHA-256 496f5486dd5a841366e9c63147027835362a654fd2f2e5bacdf90fd6b60d6e84.
  let cpfMember (i : Nat) : Bool :=
    !boolField ((arrField c.raw TaxKernel.K.«adults».name).getD i Lean.Json.null) "foreigner"
  -- ITA s.10(1)(f), s.37(3)(a): passive letting income is separate from trade income.
  -- Loss relief is for "loss incurred by that person in any trade,
  -- business, profession or vocation"; a passive rental deficit cannot reduce other income.
  -- Held official https://sso.agc.gov.sg/Act/ITA1947, 1-14 Nov 2024,
  -- SHA256 6551e0c0ef0d4c33ae4053693fa5b33d0088195dd3894d94c8062d262c017c98.
  -- rentalIncome is aggregate net passive rent; any letting-trade loss needs separate facts.
  let passiveRentalIncome := pos c.rentalIncome
  -- ITA 1947 s.37(1),(3)(a)(ii): "the amount incurred during the basis
  -- period for the year of assessment" is deducted from statutory income.
  -- Negative selfEmployment represents this person's qualifying domestic trade
  -- loss; it does not change cash wages or create a transfer to another adult.
  -- Both 2025/2026 keys; https://sso.agc.gov.sg/Act/ITA1947, held 1-14 Nov 2024,
  -- SHA256 6551e0c0ef0d4c33ae4053693fa5b33d0088195dd3894d94c8062d262c017c98.
  -- s.37(6) unabsorbed carry-forward and earlier-loss priority need separate
  -- period balances and are not modelled by this current-year income input.
  let assess (i : Nat) (a : Adult) : Int := earned a + employerCpfTaxable c i a + taxablePension i a + share passiveRentalIncome i + share ((classifiedInterest c).getD 0) i + housingBenefit i + shareBenefit i + pos (srsField i "srsTaxableWithdrawal") - pos (-a.selfEmployment)
  -- spouse's annual income for the spouse-relief test (all income incl. exempt interest/dividends)
  let incomeOf (i : Nat) (a : Adult) : Int := earned a + a.pension + share passiveRentalIncome i + share c.interest i + share c.dividends i + housingBenefit i + shareBenefit i + pos (srsField i "srsTaxableWithdrawal")
  let rows := (c.adults.zip idx).map fun (a, i) => (a, i, assess i a, incomeOf i a)
  -- the adult who claims QCR: the higher assessable income (first on a tie)
  let top : Nat := match rows with
    | [(_, _, x0, _), (_, _, x1, _)] => if x1 > x0 then 1 else 0
    | _ => 0
  let others (i : Nat) : List Int := rows.filterMap fun (_, j, _, inc) => if j ≠ i then some inc else none
  let baseReliefs (a : Adult) (i : Nat) : Int :=
    let eir := min (eirMax a.age) (earnedForRelief i a)
    let cpf := if cpfMember i then cpfAnnual (cpfAgeForMonth c i a) a.wages else 0
    -- Income Tax Act 1947 s. 39(2)(haa) (YA 2026 and subsequent years of assessment; model year 2026 =
    -- income year 2026 = YA 2027): obligatory self-employed MediSave contributions under the CPF Act 1953
    -- are deductible in full without the s. 39(2)(ha) 37 % / $37,740 voluntary-contribution cap,
    -- subject to the s. 39A $80,000 total personal income tax relief cap.
    -- Official IRAS page "Central Provident Fund (CPF) relief for self-employed / employee who is also
    -- self-employed" (updated 23 Nov 2026, SHA256 d61733661c74e9b3af4a1c1c328f89062620c93fa64ee6ae130bb766aac2aebc).
    let medisave := if cpfMember i then medisave26 a.age a.selfEmployment else 0
    let sp := if c.isCouple ∧ c.married ∧ earnedForRelief i a > 0 ∧ (others i).all (· ≤ spouseIncomeLimit) ∧ i = top then spouseRelief else 0
    eir + cpf + medisave + sp + pos (srsField i "srsRelief")
  -- QCR: "You may share the QCR ... on the same child with your spouse/ex-spouse based on an agreed apportionment ...
  -- the total claim amounts must not exceed $4,000 (QCR) ... for each child" (IRAS QCR page, law/iras_qcr.html, sha256
  -- 7b04979…). An election: the two adults' split is the one with the lowest total tax (`bestQcrSplit`); a single
  -- adult claims it all. Fix 2026-11-21 (global/monoscan): before, the higher earner always claimed it, so the
  -- couple's tax fell when the earners swapped.
  let qTotal : Int := qcrPerChild * (c.childrenUnder 16 : Nat)
  let q0 : Int := match rows with
    | [(a0, _, x0, _), (a1, _, x1, _)] =>
        bestQcrSplit x0 (baseReliefs a0 0) x1 (baseReliefs a1 1) qTotal (if top = 0 then qTotal else 0)
    | _ => qTotal
  let reliefsOf (a : Adult) (i : Nat) (assessable : Int) : Int :=
    let _ := assessable
    baseReliefs a i + (if i = 0 then q0 else qTotal - q0)
  let taxes := rows.map fun (a, i, x, _) =>
    let pension := taxablePension i a
    if nonResident i then
      let withdrawal := pos (srsField i "srsTaxableWithdrawal")
      if withdrawal > 0 && x == withdrawal then
        -- ITA s.40C(2)(a): where SRS withdrawals are the "only source of income",
        -- "15% on every dollar"; (3): not less than a resident in the same circumstances.
        -- s.10G(1),(3): ordinary early withdrawals fully taxable, 50% only on qualified facts.
        -- Both 2025/2026 keys; SSO held 1-14 Nov2024 SHA256 6551e0c0ef0d4c33ae4053693fa5b33d0088195dd3894d94c8062d262c017c98.
        max (personTax x (reliefsOf a i x)) (withdrawal * 15 / 100)
      else
        -- s.10(1)(e)/s.43(1)(b)(ii): pension is not employment subject to s.40B.
        personTax (x - pension) (reliefsOf a i (x - pension)) + pension * 24 / 100
    -- 2 Dec 2026: Income Tax Act 1947 s. 37(3)(c), (3A): a deduction of 2.5 times a
    -- donation of money to the Government or an institution of a public character (donations made up to 31 December
    -- 2026), against statutory income and outside the personal-relief cap; the household's `charitable` is taken by
    -- the adult who claims the family reliefs (`top`).
    else personTax (x - (if i = top then pos c.charitable * 5 / 2 else 0)) (reliefsOf a i x)
  let cpfs := c.adults.zipIdx.map fun (a, i) => if cpfMember i then cpfAnnual (cpfAgeForMonth c i a) a.wages else 0
  let employerCpfs := c.adults.zipIdx.map fun (a, i) => if cpfMember i then employerCpfAnnual (cpfAgeForMonth c i a) a.wages else 0
  Out.make c "SG" "SGD" (sumInts taxes) (employeeSocial := sumInts cpfs)
    (detail := [Out.d "cpfEmployerContribution" (sumInts employerCpfs),
      Out.dStr "cpfEmployeeStatute" "CPF Act 1953 First Schedule; CPF Board Table 1 from 1 January 2026; employee share rounded down to the nearest dollar; ordinary wages evenly over twelve months; https://www.cpf.gov.sg/content/dam/web/employer/employer-obligations/documents/CPFcontributionratesfrom1Jan2026.pdf",
      Out.dStr "cpfEmployerStatute" "CPF Act 1953 First Schedule; CPF Board Table 1 from 1 January 2026; employer share = rounded total contribution minus employee share; ordinary wages evenly over twelve months; official table: https://www.cpf.gov.sg/content/dam/web/employer/employer-obligations/documents/CPFcontributionratesfrom1Jan2026.pdf",
      Out.d "taxableIncome" (sumInts (rows.map fun (a, i, x, _) => pos (x - min (reliefsOf a i x) reliefCap))),
      Out.dStr "note" "interest classified by source under IRAS Interest guidance; dividends treated as tax-exempt; QCR split between two adults to minimise their tax (IRAS: agreed apportionment); no YA 2027 rebate (CPF table from 1 Jan 2026: OW ceiling $8,000, 55-60 18 %, 60-65 12.5 %)"])
    (unsupported :=
      (if c.adults.zipIdx.any (fun (a, i) => nonResident i &&
        decide (srsField i "srsTaxableWithdrawal" > 0) &&
        decide (assess i a != srsField i "srsTaxableWithdrawal")) then
        ["Nonresident SRS with other taxable income: sections 40C/40D allocation not computed"] else []) ++
      (if c.adults.zipIdx.any (fun (_, i) => decide (srsField i "srsTaxableWithdrawal" > 0)) then
        ["SRS withdrawal penalty under section 10G(2) is separate from income tax and is not computed"] else []) ++ (if c.adults.zipIdx.any (fun (a, i) =>
      [55, 60, 65, 70].contains a.age && decide (a.wages > 0) && cpfMember i && !(cpfTimingKnown c i))
      then ["CPF age boundary: birthday-before-year flag or complete birth year/month and contribution month are required; the prior contribution band is used"] else []) ++
      (if (classifiedInterest c).isNone then ["interest source not supplied or recognised: loan, bank, security and foreign-source taxability not determined"] else []) ++
      (if c.capitalGains ≠ 0 then ["gains on property/shares: taxable only if trading (IRAS); not modelled"] else []) ++
      (if c.adults.any (fun a => a.pension ≠ 0) then ["pension assessed as taxable unless government, CPF or qualified approved-fund pre-1993 exemption facts are supplied"] else []) ++
      (if c.nChildren > 0 ∧ c.adults.any (fun a => a.wages > 0) then ["working mother's child relief (WMCR) not modelled (needs the mother and the child's birth year)"] else []) ++
      (if c.adults.any (fun a => a.selfEmployment < 0) then ["negative selfEmployment is current qualifying domestic trade loss; prior balances, loss transfers and unabsorbed carry-forward not modelled"] else []))

def country : Country := { code := "SG", name := "Singapore (YA 2026)", currency := "SGD", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- CPF phase-in: no employee share up to $500, 0.6 of the excess to $750 (= 20 % of $750), 20 % above. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cpfMonthly 500 = 0 ∧ cpfMonthly 750 = 150 ∧ cpfMonthly 751 = 150 ∧ cpfMonthly 10000 = 1600
/- The 2025 table's printed maxima on OW (employee's share): $1,480 / $1,258 / $851 / $555 / $370; and the phase-in
reaches the full rate at $750 in every band (0.51 x 250 = 127.5 = 17 % of 750, rounded down to 127). -/
#guard [(40, 1600), (58, 1440), (63, 1000), (68, 600), (75, 400)].all fun (a, m) => cpfMonthlyAt a 10000 = m
#guard [(58, 135), (63, 93), (68, 56), (75, 37)].all fun (a, m) => cpfMonthlyAt a 750 = m ∧ cpfMonthlyAt a 751 = m

/- QCR election, the scan's household (family2: business income 24 428 -> 26 936 beside a spouse's wages 26 640, two
children, QCR $8,000 to share). Before: all QCR to the higher earner, tax 68 -> 6 (it fell when the earners swapped).
Now, hand check at 24 428: adult 1 reliefs EIR 1 000, chargeable 23 428 - r; spouse EIR 1 000 + CPF 5 328 = 6 328,
chargeable 20 312 - (8 000 - r). Taking r = 3 428 puts adult 1 at 20 000 and the spouse at 15 740: both in the 0 %
band, tax 0 (any split leaves 35 740 of chargeable income in all, and two $20,000 zero bands cover it). -/
private def sgFam (se : Int) : HouseholdLine :=
  { id := "s", married := true, children := [{ age := 5 }, { age := 12 }],
    adults := [{ age := 40, selfEmployment := se }, { age := 38, wages := 26640 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out (sgFam 24428)).incomeTax = 0 ∧ (out (sgFam 26936)).incomeTax = 0
/- Single earner couple: all QCR on the earner (the spouse has no income), as before. -/
#guard bestQcrSplit 60000 1000 0 0 8000 8000 = 8000

/- Compulsory self-employed MediSave relief (ITA 1947 s. 39(2)(haa), YA 2026+):
   - age 45, NTI $244,200: EIR $1,000 + MediSave $9,600 = $10,600 -> chargeable $233,600 -> tax $27,534.
   - age 55, NTI $100,080: EIR $6,000 + MediSave $10,080 = $16,080 -> chargeable $84,000 -> tax $3,810.
   - age 45, wages $96,000 + NTI $100,000: EIR $1,000 + CPF $19,200 + MediSave $9,600 = $29,800 -> chargeable $166,200 -> tax $15,066.
   - age 45, NTI $6,000: MediSave $0 -> tax $0. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "se1", adults := [{ age := 45, selfEmployment := 244200 }] }).incomeTax = 27534
#guard (out { id := "se2", adults := [{ age := 55, selfEmployment := 100080 }] }).incomeTax = 3810
#guard (out { id := "se3", adults := [{ age := 45, wages := 96000, selfEmployment := 100000 }] }).incomeTax = 15066
#guard (out { id := "se4", adults := [{ age := 45, selfEmployment := 6000 }] }).incomeTax = 0

/- O5C 13 Dec 2026: exact-value pins of the 2026 CPF, MediSave and non-resident literals. -/
-- provenance: statute (CPF Act 1953 First Schedule; CPF Board Table 1 from 1 Jan 2026, held law/cpf_rates_from1jan2026_20261213.txt sha256 8cf6df334805ecac…: "> $50 to $500 17% (TW)", "17% (TW) + 0.6 (TW - $500)", "[37% (OW)]", "16%", "12.5%", "9%", "7.5%"; total rounded to the nearest dollar, employee share down; in force 2026)
-- arithmetic: 612/12=51 > 50: 17%*51=8.67 -> 9, *12=108; 600/12=50 "or less Nil" -> 0; 3600/12=300: 17%*300=51 -> 612
-- arithmetic: 6012/12=501: total 17%*501 + 0.6*1 = 85.77 -> 86, employee 0.6*1 -> 0, employer 86*12=1032
-- arithmetic: 8400/12=700: total 119+120=239, employee 0.6*200=120, employer 119*12=1428
-- arithmetic: 9012/12=751: total 37%*751=277.87 -> 278, employee 20%*751=150.2 -> 150, employer 128*12=1536
-- arithmetic: 120000/12=10000 capped at OW ceiling 8000: 37%*8000 - 20%*8000 = 1360, *12 = 16320
#guard employerCpfAnnual 40 612 = 108 ∧ employerCpfAnnual 40 600 = 0 ∧ employerCpfAnnual 40 3600 = 612
#guard employerCpfAnnual 40 6012 = 1032 ∧ employerCpfAnnual 40 8400 = 1428 ∧ employerCpfAnnual 40 9012 = 1536 ∧ employerCpfAnnual 40 120000 = 16320
-- arithmetic (3600/12=300): 55: 17% -> 51 -> 612; 56 and 60: 16% -> 48 -> 576; 61 and 65: 12.5% -> 37.5 -> 38 -> 456;
--   66 and 70: 9% -> 27 -> 324; 71: 7.5% -> 22.5 -> 23 -> 276
#guard employerCpfAnnual 55 3600 = 612 ∧ employerCpfAnnual 56 3600 = 576 ∧ employerCpfAnnual 60 3600 = 576 ∧ employerCpfAnnual 61 3600 = 456
#guard employerCpfAnnual 65 3600 = 456 ∧ employerCpfAnnual 66 3600 = 324 ∧ employerCpfAnnual 70 3600 = 324 ∧ employerCpfAnnual 71 3600 = 276
-- arithmetic: age 71, 751/mo: total 12.5%*751=93.875 -> 94, employee 5%*751=37.55 -> 37, employer 57*12=684
#guard employerCpfAnnual 71 9012 = 684
-- provenance: statute (CPF Board Table 1 from 1 Jan 2026, employee share: "Above 55 - 60": "0.54 (TW - $500)", "[18% (OW)]"; "55 & below" "[20% (OW)]"; rounded down; in force 2026)
-- arithmetic: 9012/12=751: 18%*751=135.18 -> 135, *12=1620; 8988/12=749: 0.54*249=134.46 -> 134, *12=1608
-- arithmetic: 6000/12=500 -> nil; 6012/12=501: 0.6*1 -> 0; 120000: 20%*8000=1600, *12=19200; monthly 501 -> 0, 3000 -> 600
#guard cpfAnnual 58 9012 = 1620 ∧ cpfAnnual 58 8988 = 1608 ∧ cpfAnnual 40 6000 = 0 ∧ cpfAnnual 40 6012 = 0 ∧ cpfAnnual 40 120000 = 19200
#guard cpfMonthlyAt 40 501 = 0 ∧ cpfMonthly 3000 = 600
-- provenance: statute (CPF Board MediSave contribution rates for self-employed persons 2026, held law/cpf_marates2026_20261211.txt sha256 07592401b0df600c…: "$6,000 and below" nil; 4.00/4.50/5.00/5.25 % to $12,000; "[540+0.1800(NTI-12000)]"; "(Maximum $7,680)", "(Maximum $8,640)", "(Maximum $9,600)", "(Maximum $10,080)"; in force 2026)
-- arithmetic: NTI 100000 capped 96000: 8%=7680 (age 34), 9%=8640 (35), 10%=9600 (49), 10.5%=10080 (50)
-- arithmetic: age 40: 6000 -> 0; 6001: 4.5%*6001=270.045 -> 270; 12000: 540; 12001: 9%*(24002-18000)=540.18 -> 540;
--   18001: 9%*18001=1620.09 -> 1620; 96001 capped 96000: 8640
#guard medisave26 34 100000 = 7680 ∧ medisave26 35 100000 = 8640 ∧ medisave26 49 100000 = 9600 ∧ medisave26 50 100000 = 10080
#guard medisave26 40 6000 = 0 ∧ medisave26 40 6001 = 270 ∧ medisave26 40 12000 = 540 ∧ medisave26 40 12001 = 540
#guard medisave26 40 18001 = 1620 ∧ medisave26 40 96001 = 8640
-- provenance: statute (ITA 1947 s. 43(1)(b)(ii) "for the year of assessment 2024 and subsequent years of assessment, tax at the rate of 24% on every dollar"; s. 40C(2)(a) "15% on every dollar of the chargeable income"; held SSO 1-14 Nov 2024 sha256 6551e0c0…; in force YA 2026)
-- arithmetic: non-resident pension 123457 * 24% = 29629.68 -> 29629
-- arithmetic: non-resident, SRS withdrawal only 123457: 15% = 18518.55 -> 18518; resident scale on 123457
--   = 200+350+2800+4600+15%*3457 (518.55) = 8468.55 < 18518, so 18518
#guard (out { id := "nrp", adults := [{ age := 40, pension := 123457 }], raw := json% {"adults": [{"taxResident": false}]} }).incomeTax = 29629
#guard (out { id := "nrs", adults := [{ age := 40 }], raw := json% {"adults": [{"taxResident": false, "srsTaxableWithdrawal": 123457}]} }).incomeTax = 18518

end SgTax26
