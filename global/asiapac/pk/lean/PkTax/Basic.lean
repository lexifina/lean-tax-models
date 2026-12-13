import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Pakistan: income tax of a resident individual, tax year 2026 (1 July 2025 - 30 June 2026)

Access tier A. Statute: Income Tax Ordinance, 2001 (XLIX of 2001) as amended by the Finance Act, 2025 (in force
1 July 2025). Read and saved in `pk/law/` with sha256:
* FBR, "Income Tax Ordinance, 2001 Amended upto 31.07.2025" (download1.fbr.gov.pk, linked from
  fbr.gov.pk/Categ/Income-Tax-Ordinance/326; `ito_fbr_20250731.pdf`, sha256 3eb83def...): the text that governs tax
  year 2026.
* Pakistan Code consolidated text of 2026-10-28 (the official link Global law gives; `ito_pakistancode.pdf`, sha256
  1b611d31...): after the Finance Act, 2026; its footnotes print the tax-year-2026 wording that the Finance Act, 2026
  replaced ("Table substituted by the Finance Act, 2026. The substituted Table read as follows: ... 1% ... 11% ... 23%
  ... 30% ... 35%") and agree with the FBR text.
* Global law `pakistan/national/acts/acts/1976/employees-old-age-benefits-act` ss. 2(p), 9B (Pakistan Code 2026-10-28).

s. 74 (1): "the tax year shall be the period of twelve months ending on the 30th day of June"; tax year 2026 = the
year beginning 1 July 2025 (CONTRACTWORLD: the year beginning in 2025).
-/

namespace PkTax
open TaxKernel

/-- s. 219: "fractions of a rupee less than fifty paisa shall be disregarded and fractions ... equal to or exceeding
fifty paisa shall be treated as one rupee". -/
def r219 : Rule := { mode := .halfUp }

/-- First Schedule Part I Division I clause (2) as substituted by the Finance Act, 2025 (salaried individual, "where
the income of an individual chargeable under the head "salary" exceeds seventy-five per cent of his taxable income"):
0 to 600,000; "1% of the amount exceeding Rs. 600,000"; "Rs. 6,000 + 11% ... exceeding Rs. 1,200,000";
"Rs. 116,000 + 23% ... exceeding Rs. 2,200,000"; "Rs. 346,000 + 30% ... exceeding Rs. 3,200,000";
"Rs. 616,000 + 35% ... exceeding Rs. 4,100,000". -/
def salaried : Schedule :=
  Schedule.ofList [(0, 0), (600000, 100), (1200000, 1100), (2200000, 2300), (3200000, 3000), (4100000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem salaried_valid : TaxKernel.Schedule.wf salaried = true := by decide

/-- Division I clause (1) Table as substituted by the Finance Act, 2024 (unchanged by the Finance Act, 2025; "every
individual and association of persons except a salaried individual"): 0 to 600,000; "15% of the amount exceeding
Rs. 600,000"; "Rs. 90,000 + 20% ... exceeding Rs. 1,200,000"; "Rs. 170,000 + 30% ... exceeding Rs. 1,600,000";
"Rs. 650,000 + 40% ... exceeding Rs. 3,200,000"; "Rs. 1,610,000 + 45% ... exceeding Rs. 5,600,000". -/
def general : Schedule :=
  Schedule.ofList [(0, 0), (600000, 1500), (1200000, 2000), (1600000, 3000), (3200000, 4000), (5600000, 4500)]

-- provenance: property (well-formedness of the parameter record)
theorem general_valid : TaxKernel.Schedule.wf general = true := by decide

/-- Division I clause (2), proviso inserted by the Finance Act, 2025 (with the omission of Second Schedule Part I
clause (8), the old pension exemption): "pension received by an individual from a former employer in a tax year":
"0% of the amount" up to "rupees ten million", "5% of the amount exceeding rupees ten million". -/
/- ITO s. 12(2A)(i): "the individual who has attained the age of seventy years shall not be charged to tax on
pension income". The former-employer pension table says "Where the amount of pension received does not exceed rupees
ten million: 0% of the amount" and "Where the amount of pension received exceeds rupees ten million: 5% of the amount
exceeding rupees ten million". Under s. 12(2A)(ii), a person who "continues to work for former employer or its
associate" is taxed under Division I clause (1) or (2), as applicable. adult.pkContinuesFormerEmployer
is the employment-status declaration; mixed pension employment statuses require further facts.
FBR, Income Tax Ordinance amended to 31.07.2025, tax year 2026, s. 12(2A) and First Schedule Part I Division I,
https://download1.fbr.gov.pk/Docs/2025881983148210Income-Tax-Ordinance,-2001-Amended-upto-31.07.2025.pdf,
SHA-256 3eb83defefad0930b5d35dbbf6f3961f967a9330114f70058dac2f096a0b6812.
The quoted s.12(2A)(i)-(ii) is retained for tax year 2027 in FBR30.06.2026,
https://download1.fbr.gov.pk/Docs/2026724177725705IncomeTaxOrdinanace2001.pdf,
SHA-256 1b611d31c667107a65d3d47a97e163df2ee8ba403952930f527db11d40b32c8b. -/
def pensionSched : Schedule := Schedule.ofList [(0, 0), (10000000, 500)]

-- provenance: property (well-formedness of the parameter record)
theorem pensionSched_valid : TaxKernel.Schedule.wf pensionSched = true := by decide
def pensionTax (age : Nat) (pension : Int) : Int :=
  if age < 70 then pensionSched.tax r219 pension else 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pensionTax 69 10000000 = 0 ∧ pensionTax 69 10000001 = 0 ∧
  pensionTax 69 11000000 = 50000 ∧ pensionTax 70 11000000 = 0

/- The printed fixed amounts of both tables are the band sums (cumulative column checked). -/
def cum (s : Schedule) (x : Int) : Int := s.ticks x / BP
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cum salaried 1200000 = 6000 ∧ cum salaried 2200000 = 116000 ∧ cum salaried 3200000 = 346000 ∧
  cum salaried 4100000 = 616000
#guard cum general 1200000 = 90000 ∧ cum general 1600000 = 170000 ∧ cum general 3200000 = 650000 ∧
  cum general 5600000 = 1610000

/-- s. 4AB (Finance Act 2024; proviso Finance Act 2025): surcharge "at the rate of ten percent of the income tax
imposed under Division I of Part I of the First Schedule where the taxable income exceeds rupees ten million";
"in case of an individual deriving income chargeable under the head "Salary", ... nine percent". No marginal relief. -/
def surchargeThreshold : Int := 10000000
def surchargeRate (derivesSalary : Bool) : Int := if derivesSalary then 900 else 1000

/-- First Schedule Part I Division IIB (s. 4C super tax), column "For tax year 2026 and onwards" of the Table
substituted by the Finance Act, 2025: a rate "of the income" (the whole income, not the excess) chosen by its size:
<= 150m 0 %; 150-200m 1 %; 200-250m 1.5 %; 250-300m 2.5 %; 300-350m 3.5 %; 350-400m 5.5 %; 400-500m 7.5 %;
> 500m 10 %. -/
def superTaxRate (inc : Int) : Int :=
  if inc ≤ 150000000 then 0 else if inc ≤ 200000000 then 100 else if inc ≤ 250000000 then 150
  else if inc ≤ 300000000 then 250 else if inc ≤ 350000000 then 350 else if inc ≤ 400000000 then 550
  else if inc ≤ 500000000 then 750 else 1000
def superTax (inc : Int) : Int := divR .halfUp (superTaxRate inc * pos inc) BP

/-- Division III clause (b) as substituted by the Finance Act, 2025: "15% in the case of Real Estate Investment Trust
and cases other than those mentioned in clauses (a), (ba), (c) and (d)" (s. 5: on "the gross amount of the dividend"). -/
def dividendRate : Int := 1500
/-- Division IIIA as substituted by the Finance Act, 2025, clause (a): "20% of the yield or profit paid by a banking
company or financial institution on an account or deposit". s. 7B (3)(b): s. 7B "shall not apply to a profit on debt
that ... exceeds five million Rupees" (it is then taxable income under the normal tables). -/
def profitOnDebtRate : Int := 2000
def s7BLimit : Int := 5000000

/-- Federal ITO7B(1)-(3),151(1)(a)-(c),FirstSchedulePartI DivisionIIIA(a),(c), TY2026/TY2027:
"20% of the yield or profit paid by a banking company or financial institution on an account or deposit";
"15% ... in cases other than those mentioned in clauses (a) and (b)". Individual government-security
receipts do not fall under clause(b)'s "other than an individual". The gross5million ceiling is unchanged.
NationalSavings/PostOffice and government-security source/status are declarations; other payer categories
and exemption verification are not inferred. Held FBR31.07.2025/30.06.2026, URLs/hashes in attributedRentalIncome?. -/
def profitOnDebtSupported (category : String) : Bool :=
  category == "bankDeposit" || category == "nationalSavings" || category == "individualGovernmentSecurity"

/-- ITO7B/151/DivisionIIIA: an explicit unhandled source does not establish a listed rate. -/
def profitOnDebtRateFor (category : String) : Int :=
  if category == "nationalSavings" || category == "individualGovernmentSecurity" then 1500
  else if category == "bankDeposit" then profitOnDebtRate else 0

/-- s. 15A (1)(a): "an allowance equal to one-fifth of the rent chargeable to tax". -/
def repairsAllowance (rent : Int) : Int := rent / 5

/-- s. 61 (2) and s. 63 (2): credit = (A/B) x C, A the tax before credits, B the taxable income; C capped at 30 %
(donations, individual) or 20 % (approved pension fund) of taxable income. -/
def avgRateCredit (a b c : Int) : Int := if b ≤ 0 then 0 else divR .halfUp (a * pos c) b
def donationCap : Int := 3000
def pensionFundCap : Int := 2000

/-- EOBI Act 1976 s. 9B: "contribution shall be payable every month by an insured person at the rate of one per cent
of the wages"; s. 2 (p): "wages" means "the rates of wages as declared under the Minimum Wages for Unskilled Worker
Ordinance, 1969", i.e. the notified minimum wage (amount not reached: optional input `pkMinWageMonthly`); s. 9 (1)
proviso: none due at "the age of sixty years". -/
def eobiRate : Int := 100

structure PersonIn where
  age : Nat
  salary : Int     -- head "Salary" other than pension
  pension : Int    -- pension; s.12(2A) classification uses the employment-status declaration
  continuesFormerEmployer : Bool := false  -- s.12(2A)(ii), employer or associate
  pensionFundEligible : Bool := false  -- ss.2(19A)/63: declared pension-only credit qualification
  business : Int
  speculationBusinessLoss : Bool := false  -- ITO s.58: classification declaration, default ordinary Business
  rent : Int
  netPropertyIncome : Option Int := none  -- ITO ss.15A/56: declared current net property head
  pod : Int        -- gross profit on debt
  podCategory : String := "bankDeposit"  -- ITO7B/151/DivisionIIIA: declared eligible source, default bank deposit
  div : Int
  gains : Int := 0  -- ITO s. 4C(2)(i): capital gains in statutory super-tax income
  taxableGains : Int := 0  -- ITO ss.9-11: declared nonexempt gains for the s.4AB threshold
  taxableGiftReceipts : Int := 0  -- ITO s.39(1)(la),(3): actual declared taxable gifts
  zakat : Int
  donation : Int
  vps : Int

structure PersonOut where
  ti : Int          -- taxable income (s. 9), incl. pension
  salariedTable : Bool
  divI : Int        -- Division I tax before credits
  credits : Int
  surcharge : Int
  superTax : Int
  s7B : Int
  s5 : Int
  eobi : Int
  propertyLossSetoff : Int := 0
  businessLossSetoff : Int := 0

def person (minWage : Option Int) (p : PersonIn) : PersonOut :=
  -- ITO7B/151: only declared supported source classes establish a debt-tax computation.
  let pod := if profitOnDebtSupported p.podCategory then p.pod else 0
  let podInTI := if pod > s7BLimit then pod else 0
  -- ITO s.56(1): "except income under the head salary"; s.56(2): no property-loss carry-forward.
  -- Both TY2026/TY2027 FBR texts; signed negative rent declares an eligible net current loss.
  -- Explicit netPropertyIncome includes allowable s.15A expenses; no second repairs allowance.
  let propNet := p.netPropertyIncome.getD (if p.rent < 0 then p.rent else p.rent - repairsAllowance p.rent)
  let prop := pos propNet
  -- ITO s.56(1): salary excluded; proviso: business loss cannot reduce property income.
  -- ITO s.56(3): "loss under ... Income from Business shall be set off last".
  -- ITO s.8(1)(c): separate final-tax amounts are not reduced by "any loss".
  let otherSources := pos podInTI + pos p.taxableGiftReceipts
  let propertyLoss := pos (-propNet)
  let propertyLossAgainstBusiness := min (pos p.business) propertyLoss
  let propertyLossAgainstOther := min otherSources (propertyLoss - propertyLossAgainstBusiness)
  let propertyLossSetoff := propertyLossAgainstBusiness + propertyLossAgainstOther
  let businessAfterPropertyLoss := pos p.business - propertyLossAgainstBusiness
  let otherAfterPropertyLoss := otherSources - propertyLossAgainstOther
  -- s.58: speculation loss requires speculation income; no ordinary-source setoff.
  let businessLossSetoff := if p.speculationBusinessLoss then 0 else min (pos (-p.business)) otherAfterPropertyLoss
  let otherSourcesAfterLosses := otherAfterPropertyLoss - businessLossSetoff
  -- ITO s.12(2A)(ii): continued employment pension is taxed at ordinary Division I rates.
  -- ITO s.12(2A)(i), ss.9-11/4C(2)(ii): exempt former pensions at age70
  -- are excluded from taxable-income tests; s.12(2A)(ii) continued pensions remain chargeable.
  let taxablePension := if p.age >= 70 && !p.continuesFormerEmployer then 0 else p.pension
  let ordinaryPension := if p.continuesFormerEmployer then taxablePension else 0
  -- ITO s.39(1)(la): "property received without consideration or received as gift".
  -- FBR TY2026/TY2027 consolidations; ss.39(3),85(5) conditions declared per adult.
  let tiRest := pos (p.salary + businessAfterPropertyLoss + prop + otherSourcesAfterLosses + ordinaryPension - p.zakat)
  let ti := tiRest + (taxablePension - ordinaryPension)
  -- ITO ss.9-11/37A(4): declared nonexempt gains enter taxable-income tests,
  -- while their separate Division VII charge is not added to the ordinary tax base.
  let taxableForTests := pos (p.salary + businessAfterPropertyLoss + prop + otherSourcesAfterLosses + ordinaryPension + pos p.taxableGains - p.zakat) + (taxablePension - ordinaryPension)
  -- Division I (2): salary income "exceeds seventy-five per cent of his taxable income".
  let salariedT := 4 * (p.salary + taxablePension) > 3 * taxableForTests && taxableForTests > 0
  let main := (if salariedT then salaried else general).tax r219 tiRest
  let pen := pensionTax p.age (taxablePension - ordinaryPension)
  let divI := main + pen
  let derivesSalary := p.salary + taxablePension > 0
  -- ITO ss.9-11, 4AB: taxable income includes nonexempt Capital Gains;
  -- s.37A(4) keeps their tax in a separate block, not outside this threshold.
  -- FBR 31.07.2025 / 30.06.2026, official URLs/hashes and quotes in FIXES.md.
  let surchargeTI := taxableForTests
  let sur := if surchargeTI > surchargeThreshold then divR .halfUp (surchargeRate derivesSalary * divI) BP else 0
  let cDon := avgRateCredit divI ti (min p.donation (divR .down (donationCap * ti) BP))
  -- ITO s.63(1): eligible approved-fund contribution and income under Salary or Business.
  -- ITO s.63(2): A/B require complete assessed-tax and taxable-income amounts.
  -- The new former-pension path supports a declared pension-only profile.
  let pensionOnlyVps := p.pensionFundEligible && taxablePension > 0 &&
    p.salary == 0 && p.business == 0 && propNet == 0 && pod == 0 &&
    p.div == 0 && p.gains == 0 && p.taxableGains == 0 && p.taxableGiftReceipts == 0 && p.zakat == 0
  let cVps := if p.salary + pos p.business + ordinaryPension > 0 || pensionOnlyVps then avgRateCredit divI ti (min p.vps (divR .down (pensionFundCap * ti) BP)) else 0
  let cred := min divI (cDon + cVps)
  let s7B := if pod > s7BLimit then 0 else divR .halfUp (profitOnDebtRateFor p.podCategory * pos pod) BP
  let s5 := divR .halfUp (dividendRate * pos p.div) BP
  -- ITO s. 4C(2)(i): "profit on debt, dividend, capital gains, brokerage and commission".
  -- FBR consolidations 31.07.2025 (TY2026) and 30.06.2026 (TY2027), URLs/hashes in FIXES.md.
  let stInc := ti + pos pod - podInTI + pos p.div + pos p.gains
  let eobi := match minWage with
    | some w => if p.salary > 0 && p.age < 60 then 12 * divR .halfUp (eobiRate * w) BP else 0
    | none => 0
  { ti, salariedTable := salariedT, divI, credits := cred, surcharge := sur, superTax := superTax stInc, s7B, s5, eobi, propertyLossSetoff, businessLossSetoff }

/-- ITO section 90(4): qualifying minor-child asset income belongs to the transferor.
The explicit zero-based parent index controls. Absent that fact, higher earned income is a disclosed proxy. -/
def childAttributedInterest (c : HouseholdLine) (i : Nat) : Int :=
  let ranked := (c.adults.zipIdx).foldl (fun best (a, n) =>
    if a.wages + a.selfEmployment + a.pension > best.2 then (n, a.wages + a.selfEmployment + a.pension) else best) (0, (0 : Int))
  let kids := (TaxKernel.K.«children».arr c.raw).toList
  sumInts (kids.map fun k =>
    let idx := TaxKernel.K.«transferorAdultIndex».int k (Int.ofNat ranked.1)
    if TaxKernel.K.«age».int k < 18 && idx == Int.ofNat i then
      pos (TaxKernel.K.«childInvestmentIncome».int k) else 0)

/-- ITO ss.9-11: capitalGains declares the allocated nonexempt amount for 4AB;
 an adult pkTaxableCapitalGains supplies the actual nonexempt amount (including zero).
 Automatic asset exemption eligibility and allocation are not computed. -/
def taxableGainsFor (c : HouseholdLine) (i : Nat) (fallback : Int) : Int :=
  let rawHH := (c.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD c.raw
  let rawAdults := ((rawHH.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?).toOption.getD #[]
  let a := (rawAdults[i]?).getD Lean.Json.null
  pos ((a.getObjValAs? Int "pkTaxableCapitalGains").toOption.getD fallback)

/-- ITO s.12(2A)(ii): declaration covers all supplied pension from continued employment. -/
def continuesFormerEmployerFor (c : HouseholdLine) (i : Nat) : Bool :=
  let rawHH := (c.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD c.raw
  let rawAdults := ((rawHH.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?).toOption.getD #[]
  let a := (rawAdults[i]?).getD Lean.Json.null
  (a.getObjValAs? Bool "pkContinuesFormerEmployer").toOption.getD false

/-- ITO ss.2(19A)/63/149(1A): declaration of the pensioner and contribution conditions. -/
def pensionFundEligibleFor (c : HouseholdLine) (i : Nat) : Bool :=
  let rawHH := (c.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD c.raw
  let rawAdults := ((rawHH.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?).toOption.getD #[]
  let a := (rawAdults[i]?).getD Lean.Json.null
  (a.getObjValAs? Bool "pkPensionFundEligible").toOption.getD false

/-- ITO ss.39(1)(la),(3),85(5): actual nonexempt gift receipts, attributed to this adult.
 The amount declares completed receipt, valuation, relationship/payment conditions,
 and no other-head duplication or exemption; those conditions are not inferred. -/
def taxableGiftReceiptsFor (c : HouseholdLine) (i : Nat) : Int :=
  let rawHH := (c.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD c.raw
  let rawAdults := ((rawHH.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?).toOption.getD #[]
  let a := (rawAdults[i]?).getD Lean.Json.null
  pos ((a.getObjValAs? Int "pkTaxableGiftReceipts").toOption.getD 0)

/-- ITO ss.15A/56: this adult's documented eligible current-year net property head.
 Negative amounts are losses; attribution, allowable expenses and absence of duplication are declarations.
 Current property losses are applied to positive Business and ordinary Other Sources in person/person26;
 capital-head adjustments and loss carry-forward are uncomputed. -/
def netPropertyIncomeFor (c : HouseholdLine) (i : Nat) : Option Int :=
  let rawHH := (c.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD c.raw
  let rawAdults := ((rawHH.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?).toOption.getD #[]
  let a := (rawAdults[i]?).getD Lean.Json.null
  (a.getObjValAs? Int "pkNetPropertyIncome").toOption

/-- ITO s.58: supplied negative business income is speculation loss when this declaration is true. -/
def speculationBusinessLossFor (c : HouseholdLine) (i : Nat) : Bool :=
  let rawHH := (c.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD c.raw
  let rawAdults := ((rawHH.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?).toOption.getD #[]
  let a := (rawAdults[i]?).getD Lean.Json.null
  (a.getObjValAs? Bool "pkSpeculationBusinessLoss").toOption.getD false

/-- ITO s.66(1): "the share of each person in the income from the property".
Federal Pakistan, TY2026/TY2027; held FBR 31.07.2025 / 30.06.2026 PDFs:
https://download1.fbr.gov.pk/Docs/2025881983148210Income-Tax-Ordinance,-2001-Amended-upto-31.07.2025.pdf
SHA256 3eb83defefad0930b5d35dbbf6f3961f967a9330114f70058dac2f096a0b6812
https://download1.fbr.gov.pk/Docs/2026724177725705IncomeTaxOrdinanace2001.pdf
SHA256 1b611d31c667107a65d3d47a97e163df2ee8ba403952930f527db11d40b32c8b.
Complete adult.pkRentalIncome amounts declare each owner's actual gross rental income;
otherwise household.pkRentalOwner declares the sole owner's zero-based adult index.
Ownership and ascertainable shares are input facts, not inferred from marital status.
An explicit adult.pkNetPropertyIncome remains the complete net property head. -/
def attributedRentalIncome? (c : HouseholdLine) (i : Nat) : Option Int :=
  let rawHH := (c.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD c.raw
  let rawAdults := ((rawHH.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?).toOption.getD #[]
  let amounts := (List.range c.adults.length).map fun k =>
    ((rawAdults[k]?).getD Lean.Json.null).getObjValAs? Int "pkRentalIncome"
  if c.adults.length > 0 && rawAdults.size == c.adults.length && amounts.all (·.isOk) then
    (amounts[i]?).bind (fun x => x.toOption)
  else
    match (rawHH.getObjValAs? Int "pkRentalOwner").toOption with
    | some owner => if owner >= 0 && owner < Int.ofNat c.adults.length then
        some (if owner == Int.ofNat i then c.rentalIncome else 0)
      else none
    | none => none

def rentalOwnershipNotes (c : HouseholdLine) : List String :=
  if c.adults.length > 1 && c.rentalIncome != 0 && (attributedRentalIncome? c 0).isNone then
    ["ITO s.66(1): actual ownership and definite ascertainable shares are not supplied. Existing aggregate rent allocation is a convention, not an ownership determination. Supply household.pkRentalOwner for a sole owner, or complete adult.pkRentalIncome amounts for all adults; adult.pkNetPropertyIncome declares the complete documented net head. Invalid owner indexes and incomplete gross allocations do not establish ownership."]
  else []

/-- ITO151(1)(a)-(c)/DivisionIIIA: source category of this individual's debt return. -/
def profitOnDebtCategoryFor (c : HouseholdLine) (i : Nat) : String :=
  let rawHH := (c.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD c.raw
  let rawAdults := ((rawHH.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?).toOption.getD #[]
  let a := (rawAdults[i]?).getD Lean.Json.null
  -- ITO7B/151: a supplied malformed class does not establish bank-deposit status.
  let householdCategory := match (rawHH.getObjVal? TaxKernel.K.«pkProfitOnDebtCategory».name).toOption with
    | none => "bankDeposit"
    | some _ => (rawHH.getObjValAs? String "pkProfitOnDebtCategory").toOption.getD ""
  match (a.getObjVal? TaxKernel.K.«pkProfitOnDebtCategory».name).toOption with
  | none => householdCategory
  | some _ => (a.getObjValAs? String "pkProfitOnDebtCategory").toOption.getD ""

def profitOnDebtNotes (c : HouseholdLine) : List String :=
  if c.interest == 0 then [] else
    ["ITO7B/151(1)(a)-(c)/DivisionIIIA, TY2026/TY2027: bankDeposit is the existing default20% gross source assumption. adult.pkProfitOnDebtCategory, or household.pkProfitOnDebtCategory, declares nationalSavings (NationalSavings/PostOffice) or individualGovernmentSecurity at15%. Individual receipt, eligible payer/account/security and absence of exemption are declared facts. Explicit unknown categories receive no debt charge and an unsupported result; no listed source rate is inferred. Other supplied income heads remain active. Mixed debt classes, other section151 payer categories and independent exemption/ownership verification are not computed. Gross debt return above5million remains ordinary taxable income before permitted current loss setoff."]

def compute (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let minWage := c.int? "pkMinWageMonthly"
  let zak := (c.int? "zakat").getD 0
  let ps := (c.adults.zip (List.range n)).map fun (a, i) =>
    ({ age := a.age, salary := a.wages, pension := a.pension, business := a.selfEmployment,
       rent := (attributedRentalIncome? c i).getD (share c.rentalIncome i), pod := share c.interest i + childAttributedInterest c i, div := share c.dividends i,
       podCategory := profitOnDebtCategoryFor c i,
       zakat := if i = 0 then zak else 0, donation := if i = 0 then c.charitable else 0,
       vps := if i = 0 then c.pensionContributions else 0,
       gains := share c.capitalGains i,
       taxableGains := taxableGainsFor c i (share c.capitalGains i),
       taxableGiftReceipts := taxableGiftReceiptsFor c i,
       netPropertyIncome := netPropertyIncomeFor c i,
       speculationBusinessLoss := speculationBusinessLossFor c i,
       continuesFormerEmployer := continuesFormerEmployerFor c i,
       pensionFundEligible := pensionFundEligibleFor c i } : PersonIn)
  let rs := ps.map (person minWage)
  let s (f : PersonOut → Int) := sumInts (rs.map f)
  Out.make c "PK" "PKR" (s fun r => r.divI - r.credits)
    (surtaxes := [("surcharge4AB", s (·.surcharge)), ("superTax4C", s (·.superTax)),
                  ("profitOnDebt7B", s (·.s7B)), ("dividend5", s (·.s5))])
    (employeeSocial := s (·.eobi))
    -- ITO s.39(1)(la),(3): disclose the actual declared gift amount consumed by PIT.
    (detail := [Out.d "businessLossSetoff56" (s (·.businessLossSetoff)),
                 Out.d "propertyLossSetoff56" (s (·.propertyLossSetoff)),
                 Out.d "taxableGiftReceipts39" (sumInts (ps.map (·.taxableGiftReceipts))),
      Out.d "taxableIncome" (s (·.ti)), Out.d "taxBeforeCredits" (s (·.divI)),
      Out.d "credits61_63" (s (·.credits)),
      Out.dStr "table" (String.intercalate "," (rs.map fun r => if r.salariedTable then "salaried(Div I (2))" else "general(Div I (1))"))])
    (unsupported := profitOnDebtNotes c ++ rentalOwnershipNotes c ++ (if ps.any (fun p => p.business < 0 || p.rent < 0 || p.netPropertyIncome.getD 0 < 0) then ["ITO ss.56(1),(3),57,58: negative selfEmployment declares a current ordinary Business loss unless adult.pkSpeculationBusinessLoss declares speculation. Current property loss first offsets positive business and then ordinary Other Sources; ordinary business loss offsets remaining ordinary Other Sources last. Salary and property income are protected from business-loss setoff; separate final-tax bases are not reduced. Capital-head adjustments, speculation-only income offsets, business-loss carry-forward and automatic expense/classification verification are not computed."] else []) ++ (if ps.any (·.taxableGiftReceipts > 0) then ["ITO ss.39(1)(la),(3),85(5): adult.pkTaxableGiftReceipts is that adult's actual nonexempt received-gift amount, with receipt/valuation/relationship/payment and exemption conditions declared. It enters ordinary income, the Salary 75% test, section 4AB and section 4C. Loans, deposits, promised gifts, other-head income and automatically inferred relationship/payment eligibility are not computed. An adult tax-only declaration does not establish an additional cash transfer. Completed transfer records supply cash resources through the global contract; overlap reconciliation between declarations and records is not computed."] else []) ++ (if c.capitalGains ≠ 0 then ["aggregate capitalGains is included in section 4C income and declares nonexempt gains for the section 4AB threshold; adult pkTaxableCapitalGains overrides the allocated nonexempt amount, including zero for exempt gains. Asset exemption eligibility is not calculated. Separate sections 37/37A tax needs asset, acquisition and disposal facts (global listedShares disposals are handled separately)"] else []) ++
      (if minWage.isNone && c.adults.any (·.wages > 0) then ["EOBI employee contribution (EOBI Act s. 9B: 1 % of the notified minimum wage) needs pkMinWageMonthly; employeeSocial 0"] else []) ++
      -- ITO7B/151/DivisionIIIA: profitOnDebtNotes above states the actual declared source and unsupported scope.
      (if c.pensionContributions > 0 then ["ITO ss.2(19A),63,149(1A): adult.pkPensionFundEligible declares an eligible Pakistani holding valid NTN/CNIC/NICOP, qualifying approved-fund contributions, combined scheme cap compliance and no excluded balance transfer. The new former-pension credit also requires a complete pension-only profile, with no other separately assessed income or allowances; missing or false declaration leaves it unclaimed. Mixed former-pension profiles are not computed under the new credit path because complete section 63 A/B amounts are not available. Existing wage/business/continued-employment qualification is declared through pensionContributions; eligibility and documents are not independently verified."] else []) ++
      (if c.adults.any (·.pension > 0) then ["ITO s. 12(2A)(ii): adult.pkContinuesFormerEmployer declares that the supplied pension is from an employer or associate for whom the adult continues to work; true uses ordinary Division I rates. The default false treats it as a former-employer pension. Mixed pension employment statuses and independent eligibility verification are not computed. Statutory pension year2026, FBR ITO31July2025 section12(2A); held official source SHA2563eb83defefad0930b5d35dbbf6f3961f967a9330114f70058dac2f096a0b6812"] else []) ++
      ["provincial social security and workers' funds are employer-side; Workers' Welfare/Participation Funds not modelled"])

def country : Country :=
  { code := "PK", name := "Pakistan (tax year 2026: July 2025 - June 2026)", currency := "PKR", year := "2026 (2025-26)",
    compute := compute }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : salaried.progressive = true := by decide
theorem general_progressive : general.progressive = true := by decide

/-- The tax-year-2026 salaried table as a kernel `sched` (for the generic theorems). -/
abbrev sched : Schedule := salaried

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/- s. 4AB surcharge notch: at 10,000,000 of salaried taxable income the surcharge is nothing; one rupee more costs 9 %
of the whole Division I tax (241,290 rupees). -/
def salariedTotal (ti : Int) : Int :=
  let t := salaried.tax r219 ti
  t + (if ti > surchargeThreshold then divR .halfUp (surchargeRate true * t) BP else 0)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard salariedTotal 10000001 - salariedTotal 10000000 = 241290

/- s. 7B (3)(b) cliff: a single salaried earner of 2,400,000 whose bank profit rises from 5,000,000 to 5,000,001:
the profit leaves the 20 % separate tax and joins taxable income; salary is then below 75 % of taxable income, so the
general table (45 % top rate) applies to everything. -/
def podCase (pod : Int) : Int :=
  let r := person none { age := 40, salary := 2400000, pension := 0, business := 0, rent := 0, pod := pod, div := 0,
                         zakat := 0, donation := 0, vps := 0 }
  r.divI - r.credits + r.surcharge + r.superTax + r.s7B + r.s5
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard podCase 5000000 = 1162000 ∧ podCase 5000001 = 2420000

/- Division I clause (2) 75 % test: a salaried individual (3,000,000 salary) with business income; when the business
income passes one third of the salary the whole income moves to the general table. -/
def mixCase (bus : Int) : Int :=
  let r := person none { age := 40, salary := 3000000, pension := 0, business := bus, rent := 0, pod := 0, div := 0,
                         zakat := 0, donation := 0, vps := 0 }
  r.divI - r.credits + r.surcharge
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mixCase 999999 = 586000 ∧ mixCase 1000000 = 970000

/- s. 4C super tax is a rate of the whole income: 1 % of 150,000,001 at the first rupee over 150 million. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard superTax 150000001 - superTax 150000000 = 1500000

end PkTax

-- B3 band statute tests: begin (expected values: marginal-band arithmetic on the band starts and rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/ito2001_fbr_upto20260630_20261211.txt: "00 Rs. 30,000 + 15% of the amount but does not exceed Rs. 2,200,000 exceeding Rs. 1,200,000 4. Where taxable income exceeds Rs. 2,200,000 Rs. 180,000 + 25% of the amount but does not exceed Rs. 3,200,000 exceeding Rs. 2,200,000 5. Where taxable income exceeds Rs. 3,200,000 Rs. 430,000 + 30% of the amount but does not exceed Rs. 4,100,000 exceeding Rs. 3,200,000 6. Where taxable income ex", quoted; bands as printed: from 0: 0 %; from 600,000: 1 %; from 1,200,000: 11 %; from 2,200,000: 23 %; from 3,200,000: 30 %; from 4,100,000: 35 %): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard PkTax.salaried.ticks 599999 == 0
#guard PkTax.salaried.ticks 600000 == 0
#guard PkTax.salaried.ticks 600001 == 100
#guard PkTax.salaried.ticks 1199999 == 59999900
#guard PkTax.salaried.ticks 1200000 == 60000000
#guard PkTax.salaried.ticks 1200001 == 60001100
#guard PkTax.salaried.ticks 2199999 == 1159998900
#guard PkTax.salaried.ticks 2200000 == 1160000000
#guard PkTax.salaried.ticks 2200001 == 1160002300
#guard PkTax.salaried.ticks 3199999 == 3459997700
#guard PkTax.salaried.ticks 3200000 == 3460000000
#guard PkTax.salaried.ticks 3200001 == 3460003000
#guard PkTax.salaried.ticks 4099999 == 6159997000
#guard PkTax.salaried.ticks 4100000 == 6160000000
#guard PkTax.salaried.ticks 4100001 == 6160003500
#guard PkTax.salaried.ticks 4510000 == 7595000000
-- provenance: statute (law/ito2001_fbr_upto20260630_20261211.txt: "1,200,000 but does not exceed Rs. amount exceeding Rs. 4. 1,600,000 Where taxable income exceeds .. Rs. 1,200,000 Rs. 170,000 + 30% of the 1,600,000 but does not exceed Rs. amount exceeding Rs. 3,200,000 1,600,000 5. Where taxable income exceeds Rs. Rs. 650,000 + 40% of the 3,200,000 but does not exceed Rs. amount exceeding Rs. 5,600,000 3,200,000 6. Where taxable income exceeds Rs. Rs.", quoted; bands as printed: from 0: 0 %; from 600,000: 15 %; from 1,200,000: 20 %; from 1,600,000: 30 %; from 3,200,000: 40 %; from 5,600,000: 45 %): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard PkTax.general.ticks 599999 == 0
#guard PkTax.general.ticks 600000 == 0
#guard PkTax.general.ticks 600001 == 1500
#guard PkTax.general.ticks 1199999 == 899998500
#guard PkTax.general.ticks 1200000 == 900000000
#guard PkTax.general.ticks 1200001 == 900002000
#guard PkTax.general.ticks 1599999 == 1699998000
#guard PkTax.general.ticks 1600000 == 1700000000
#guard PkTax.general.ticks 1600001 == 1700003000
#guard PkTax.general.ticks 3199999 == 6499997000
#guard PkTax.general.ticks 3200000 == 6500000000
#guard PkTax.general.ticks 3200001 == 6500004000
#guard PkTax.general.ticks 5599999 == 16099996000
#guard PkTax.general.ticks 5600000 == 16100000000
#guard PkTax.general.ticks 5600001 == 16100004500
#guard PkTax.general.ticks 6160000 == 18620000000
-- provenance: statute (law/ito2001_fbr_upto20260630_20261211.txt: "ion (1A) of Section 235 shall be as set out in the TABLE under:- TABLE S. No Gross amount of monthly bill Tax (1) (2) (3) 1. Where the amount does not exceed Rs. 30,000 Rs.3,000 2. Where the amount exceeds Rs. 30,000 but does not exceed Rs. Rs.5,000 50,000 3. Where the amount exceeds Rs. 50,000 but does not exceed Rs. Rs.10,000 100,000 4. Retailers and service providers as notified by th", quoted; bands as printed: from 0: 0 %; from 100,000: 5 %; money x100): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard PkTax.pensionSched.ticks 9999999 == 0
#guard PkTax.pensionSched.ticks 10000000 == 0
#guard PkTax.pensionSched.ticks 10000001 == 500
#guard PkTax.pensionSched.ticks 11000000 == 500000000
-- B3 band statute tests: end
