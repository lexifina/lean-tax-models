import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Sierra Leone: income tax of a resident individual, Income Tax Act 2000 as amended, year of assessment 2025

Sources (National Revenue Authority "Tax Laws & Regulations" page, nra.gov.sl/tax-laws, files on
webtestcms.nra.gov.sl/uploads/, fetched from the laptop (nra.gov.sl does not answer the build server); files in `sl/law/`):
* Income Tax Act 2000 as amended to Finance Act 2017 (NRA compilation): s. 4(1) and First Schedule Part I "Rates of tax
  applicable to individuals resident in Sierra Leone"; s. 38(2): "An individual's contributions to a complying
  retirement fund shall be allowable to the extent of thirty percent of his employment income".
* Finance Act 2020 (scan, OCR checked against the page image of p. 14), "Come into operation on the 1st day of January,
  2020", s. 21: "The First Schedule to the Income Tax Act, 2000 is amended: (a) by repealing and replacing Part 1 with
  the following: If annual chargeable income is | The tax is | Less or equal to 7,200,000.00 | Nill | >Le7,200,000 but
  up to -Le14,400,000 | 15% | >14,400,000 but up to-21,600,000 | 20% | >21,600,000 but up to-28,800,000 | 25% | >Above
  28,800,000 | 30%". (It replaced the Finance Act 2019 s. 11 table, whose second line printed "Le12,000,0000".)
* Finance Acts 2021, 2022, 2023, 2024, 2025 and 2026 read: none amends Part I of the First Schedule (2023-2025 amend
  Parts II-IV and other sections).
* Redenomination of the Leone Regulations 2024 (S.I. No. 4 of 2024, SierraLII source PDF, Internet Archive capture
  2024-10-07): "redenomination" means converting the existing currency "whereby the face value of bank notes and coins
  is divided by one thousand"; reg. 3(6): "From the appointed date all amounts expressed in the existing currency shall
  automatically be converted into the redenominated currency"; reg. 14: converted amounts rounded to 2 decimals. The
  model therefore works in new leones (SLE): Le 7,200,000 = NLe 7,200. (Reg. 10(3) also says amounts in an Act enacted
  before the appointed date "shall be deemed to be an amount expressed in the redenominated currency": FINDINGS.)
W5 pattern A (2026-11-20): **National Social Security and Insurance Trust Act, 2001 (Act No. 5 of 2001)**
(sierra-leone.org/Laws/2001-5.pdf, scan, OCR; `sl/law/w5/`) s. 25 (1): "Every employer of an establishment shall deduct
from the earnings of every worker in the establishment immediately at the end of each month, a worker's contribution
of an amount equal to 5% of the worker's earnings for that month"; s. 25 (2): employer 10 %; s. 2: "earning" means all
emoluments earned on duty and paid in cash at fixed intervals (allowances included, presents excluded); no ceiling or
floor in the Act; s. 20 (2): "Contributions to the Trust shall be tax deductible" (also within ITA s. 38 (2), 30 %).
Amending Acts after 2001 were not checked. Input `nassitEmployee` (annual, first adult), when given, replaces the
statutory amount as before; `"w5Contrib": false` restores the pre-W5 model.
-/

namespace SlTax
open TaxKernel

/-- First Schedule Part I (Finance Act 2020 s. 21), annual, in new leones (old leones / 1,000). -/
def sched : Schedule := Schedule.ofList [(0, 0), (7200, 1500), (14400, 2000), (21600, 2500), (28800, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
/-- s. 38(2). -/
def retirementCapPct : Int := 3000

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- W5 pattern A: NASSIT Act 2001 s. 25 (1), worker 5 % of earnings (no ceiling). -/
def nassitWorkerBp : Int := 500
def nassitWorker (w : Int) : Int := pct nassitWorkerBp (pos w)
/- s. 25 (1)-(2): 5 % worker + 10 % employer = 15 %, the self-employed rate of s. 25 (4). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nassitWorkerBp + 1000 = 1500 ∧ nassitWorker 60000 = 3000

private def centsPerLeone : Int := 100

private def personAmounts (nassitCents : Int) (adult : Adult) : Int × Int :=
  let wageCents := centsPerLeone * pos adult.wages
  let deduction := min (pos nassitCents) (pct retirementCapPct wageCents)
  -- ITA 2000 s. 23(1)(g): a pension from a former employment is employment income, on the same annual scale
  let baseCents := pos (wageCents + centsPerLeone * adult.selfEmployment + centsPerLeone * pos adult.pension - deduction)
  -- Finance Act 2020 s. 21, First Schedule Part I: apply the annual bands to each individual's chargeable income.
  ((sched.mapLo (· * centsPerLeone)).ticks baseCents, baseCents)

/-- ITA 2000 s. 120(3)(a); Finance Act 2022 s. 11: "non taxable threshold of Le600,000 monthly or Le7,200,000 per
annum" (SLE 7,200 after redenomination). -/
def rentThreshold : Int := 7200
/-- First Schedule Part IV "Rents": 10 % (Finance Act 2024 s. 12 (b)); 15 % from 1 January 2026 (Finance Act 2026 s. 13 (b)). -/
def rentBpOf (year : Nat) : Int := if year ≥ 2026 then 1500 else 1000
def rentTaxOf (year : Nat) (rent : Int) : Int := divR .down (pos (rent - rentThreshold) * rentBpOf year) BP
/-- ITA 2000 s. 57(1) as replaced by the Finance Act 2021 s. 13: "at the rate of 25 percent of the capital gain". -/
def cgtBp : Int := 2500
def cgtOf (gain : Int) : Int := divR .down (pos gain * cgtBp) BP

-- provenance: statute (Finance Act 2026 s. 13 (b) rent 15 %; FA 2022 s. 11 threshold SLE 7,200: rent 17,654 ->
-- 15 % x (17,654 - 7,200) = 15 % x 10,454 = 1,568.1 -> 1,568; 2025 (10 %, FA 2024): 1,045.4 -> 1,045)
#guard rentTaxOf 2026 17654 = 1568 ∧ rentTaxOf 2025 17654 = 1045 ∧ rentTaxOf 2026 7200 = 0
-- provenance: statute (ITA s. 57(1) as replaced by FA 2021 s. 13, 25 %: gain 123,457 -> 30,864.25 -> 30,864)
#guard cgtOf 123457 = 30864
-- provenance: statute (FA 2020 s. 21 First Schedule Part I, new leones: income 25,000 -> 0 on 7,200 + 15 % x 7,200
-- = 1,080 + 20 % x 7,200 = 1,440 + 25 % x (25,000 - 21,600) = 850 -> 3,370; income 31,111 -> 1,080 + 1,440 +
-- 25 % x 7,200 = 1,800 + 30 % x 2,311 = 693.3 -> 5,013.3 leones = 501,330 cents, in ticks x 10,000 BP)
#guard sched.tax {} 25000 = 3370 ∧ (sched.mapLo (· * 100)).ticks 3111100 = 501330 * 10000

-- provenance: statute (FA 2020 First Schedule Part I on cents, 1 leone = 100 cents: wages 25,000 leones = 2,500,000
-- cents, no deduction -> tax 3,370 leones (worked above) = 337,000 cents = 337,000 x 10,000 ticks)
#guard (personAmounts 0 { age := 40, wages := 25000 }).1 = 337000 * 10000 ∧ (personAmounts 0 { age := 40, wages := 25000 }).2 = 2500000

def out (c : HouseholdLine) : Out :=
  let nassitIn := (c.int? "nassitEmployee").getD 0
  let w5 := (c.bool? "w5Contrib").getD true
  let useStat := w5 && nassitIn == 0
  -- NASSIT Act 2001 ss. 20(2), 25(1): the deductible share is 5% of earnings, including fractional leones.
  let nassitCentsOf (adult : Adult) (index : Nat) : Int :=
    if useStat then nassitWorker (centsPerLeone * adult.wages) else if index = 0 then centsPerLeone * nassitIn else 0
  -- NASSIT Act 2001 s. 25(1): retain each worker's 5 % share until the total is reported in whole SLE.
  let nassit := if useStat then pct nassitWorkerBp (sumInts (c.adults.map fun a => pos a.wages)) else nassitIn
  let amounts := c.adults.zipIdx.map fun (adult, index) => personAmounts (nassitCentsOf adult index) adult
  let incomeTax := divR .down (sumInts (amounts.map (·.1))) (centsPerLeone * BP)
  -- ITA 2000 s. 120(3)(a) and the rate table of the Finance Act 2024 (Rents 10 %): rental income tax of a resident at
  -- 10 % of the rent above the annual threshold of SLE 7,200 (Finance Act 2022 s. 11: "non taxable threshold of
  -- Le600,000 monthly or Le7,200,000 per annum": read 2 Dec 2026 in the Act itself, NRA tax-laws page,
  -- exchange/law/SL/The_Finance_Act_2022_e416cfed24.pdf). From 1 January 2026 the rate is 15 %: Finance Act 2026
  -- s. 13 (b) amends the First Schedule "Part IV by repealing the 10% rate corresponding to the 'rent' item under the
  -- 'type of payment' column of that part and replacing it with 15%" (the Act came into operation on 1 January 2026).
  let rentTax := rentTaxOf c.year c.rentalIncome
  -- ITA 2000 s. 57(1) as replaced by the Finance Act 2021 s. 13: "Capital gains tax shall be payable by a chargeable
  -- person at the rate of 25 percent of the capital gain" (the household's net `capitalGains`; s. 61 exemptions not read)
  let cgt := cgtOf c.capitalGains
  let incomeTax := incomeTax + rentTax + cgt
  let chargeableIncome := divR .down (sumInts (amounts.map (·.2))) centsPerLeone
  let unsup :=
    (if c.rentalIncome ≠ 0 then [(if c.year ≥ 2026 then "rent: 15 % (Finance Act 2026 s. 13 (b))" else "rent: 10 % (Finance Act 2024)") ++ " of the gross rent above SLE 7,200 a year (ITA s. 120(3)(a); Finance Act 2022 s. 11); repairs allowance not read"] else []) ++
    (if c.capitalGains ≠ 0 then ["capitalGains: 25 % (ITA s. 57(1), Finance Act 2021 s. 13); s. 61 exemptions not read"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pension: taxed as employment income on the annual scale (ITA s. 23(1)(g)); statutory NASSIT benefits and lump sums not told apart"] else [])
  Out.make c "SL" "SLE" incomeTax (employeeSocial := pos nassit)
    (detail := [Out.d "chargeableIncome" chargeableIncome,
      Out.dStr "currency" "new leones (SLE); the Act's amounts are in old leones, divided by 1,000 (Redenomination Regulations 2024 reg. 3(6))",
      Out.dStr "note" "individual taxation; First Schedule Part I (Finance Act 2020) on chargeable income"])
    (unsupported := unsup ++ [if useStat then "NASSIT worker 5 % (Act 2001 s. 25 (1)) deducted (s. 20 (2)); amending Acts after 2001 not checked" else "NASSIT employee contribution: Act not reached; input nassitEmployee (annual SLE, first adult) deducted under s. 38(2)",
      "allowances and benefits exemptions of the Act not modelled (gross wage taxed)", "business income taxed on the same scale without business deductions"])

def country : Country := { code := "SL", name := "Sierra Leone (Income Tax Act 2000)", currency := "SLE", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Hand-computed: tax at the top of each band (NLe): 1,080 at 14,400; 2,520 at 21,600; 4,320 at 28,800. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax Rule.unitDown 14400 = 1080 ∧ sched.tax Rule.unitDown 21600 = 2520 ∧ sched.tax Rule.unitDown 28800 = 4320

end SlTax
