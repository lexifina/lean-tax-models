import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Zambia: income tax on individuals, charge year 2025 (1 January - 31 December 2025)

Access tier B: the rate bands are statute (amending Acts read in full), but the consolidated Income Tax Act (Cap. 323)
and the contribution regulations were not reached (ZambiaLII document pages answer a Cloudflare challenge to every
host; only its search API answers). Sources, National Assembly of Zambia (parliament.gov.zm/acts-of-parliament, PDFs
fetched from the laptop 2026-11-20, sha256 in `zm/law/SHA256SUMS`):
* Income Tax (Amendment) Act No. 22 of 2023, s. 1 (2): "This Act shall come into operation on 1st January, 2024";
  s. 11 (a): Charging Schedule para 2 (1) item (c) "sixty-one thousand two hundred Kwacha"; (d) "on the balance of so
  much of an individual's income as exceeds sixty-one thousand two hundred Kwacha but does not exceed eighty-five
  thousand two hundred Kwacha, at the rate of twenty percent per annum"; (e) "... exceeds eighty-five thousand two
  hundred Kwacha but does not exceed one hundred and ten thousand four hundred Kwacha, at the rate of thirty percent";
  (f) "... exceeds one hundred and ten thousand four hundred Kwacha, at the rate of thirty-seven percent per annum".
* Item (c) is the zero-rate band: Income Tax (Amendment) Act 1 of 2008 refers to "zero per centum per annum as set out
  in clause (c) of subparagraph (1) of paragraph 2 of the Charging Schedule" (ZambiaLII search snippet, page 7).
* Income Tax (Amendment) Act No. 22 of 2024 (in operation 1 January 2025): amends para 5-7 (turnover on letting, gaming,
  WHT) but not para 2 (1): the 2024 bands apply to 2025. Act No. 10 of 2025 (assent 8 August 2025: minimum
  alternative tax s. 14A, 1 % of turnover; WHT on non-resident interest 20 %) does not touch para 2. Act No. 17 of
  2025 comes into operation on 1 January 2026.
Contributions: National Pension Scheme Act 1996 (Cap. 256) with the Pensionable Earnings Regulations (SI 22 of 2000:
"calculated at ten per centum of pensionable [earnings]", search snippet only; the employee share and the 2025 ceiling
not reached) and National Health Insurance Act 2018 s. 15 (1): "an employee's contribution consisting of the
employer's contribution and the employee's contribution at a prescribed percentage" (SI 63 of 2019 not reached).
W5 pattern A (2026-11-20): NAPSA employee contribution modelled from the NAPSA public notice "Revision in Contribution
Ceiling for the Year 2025" (7 January 2025; Internet Archive copy of napsa.co.zm, `zm/law/w5/`): "the maximum monthly
deductible employee's contribution amount for the year 2025 has been revised to ZMW1,708.20 and correspondingly, the
maximum monthly payable employee and employer statutory contribution amount has moved to ZMW3,416.40 ... The NAE
figure for 2025 has increased to ZMW8,541.00 ... The contribution rate, however, remains unchanged at 10 percent of an
employee's monthly gross earnings" (half each: NAPSA contributions page "Employee: 5% of gross earnings"). Ceiling
ZMW 34,164 a month (1,708.20 / 5 % = 4 x NAE 8,541). Its income-tax deductibility (ITA s. 37 and the Charging Schedule
in the consolidated Act) was not reached: no deduction (unchanged). NHIMA (Act 2018 s. 15 (1), "prescribed percentage")
stays unsupported: SI 63 of 2019 was reached only as a truncated scan (Internet Archive copy cut at 1 MiB; NHIMA site
404; ZambiaLII Cloudflare). Input `"w5Contrib": false` drops NAPSA.
Unit: individual (para 2 (1) charges "an individual's income").
-/

namespace ZmTax
open TaxKernel

/-- Charging Schedule para 2 (1) (c)-(f) as amended by Act 22 of 2023 (charge years 2024 and 2025). -/
def sched : Schedule :=
  Schedule.ofList [(0, 0), (61200, 2000), (85200, 3000), (110400, 3700)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/-- NAPSA employee share: 5 % (500 bp) of gross earnings up to ZMW 34,164 a month (2025 notice, National Pension Scheme Act Cap. 256 & SI 22 of 2000), annual base; nearest whole Kwacha (statute specifies ngwee amounts, e.g. ZMW 1,708.20/mo, with no whole-Kwacha truncation). -/
def napsa : Contribution := { Contribution.flatCapped "NAPSA" 500 (34164 * 12) with round := Rule.unitHalfUp }

-- provenance: property (well-formedness of the parameter record)
theorem napsa_valid : TaxKernel.Contribution.wf napsa = true := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard napsa.amount (34164 * 12) = 20498   -- 12 x 1,708.20 = 20,498.40 -> 20,498 nearest whole kwacha
#guard napsa.amount 1518 = 76              -- 5 % of 1,518 = 75.90 -> 76
#guard napsa.amount 600000 = 20498
#guard napsa.amount 100000 = 5000

def personTax (ti : Int) : Int := sched.tax Rule.unitDown (pos ti)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard personTax 61200 = 0 ∧ personTax 85200 = 4800 ∧ personTax 110400 = 4800 + 7560

/-- Rental income turnover tax (2025): Charging Schedule para 5 (e) as amended by Income Tax (Amendment) Act No. 22 of 2024
s. 15 (a) (ii) (in operation 1 Jan 2025; held `world/B09-southern-africa/zm/law/ita_amend_22_2024.pdf`, sha256
`9f0b2709b915ee4883871c1d63ded9208fc0ca81cef12910d8835065650126a2`):
"(e) the maximum rate of tax for the turnover received by a person or partnership from the letting of property shall be—
(i) zero percent per annum on turnover as does not exceed twelve thousand kwacha;
(ii) four percent per annum on turnover between twelve thousand and eight hundred thousand kwacha;
(iii) sixteen percent per annum on turnover as exceeds eight hundred thousand kwacha;".
Graduated bands confirmed by official ZRA Rental Income Tax 2025 brochure (held `owners/ZM/law/zra/Rental-Income-Tax-2025.pdf`,
sha256 `3c5dba31047760c0cb1824542fa6623fe0c0ef4f965c9f46b27270fe55e5126d`, annual K1,000,000 worked example = K63,520). -/
def rentalSched25 : Schedule :=
  Schedule.ofList [(0, 0), (12000, 400), (800000, 1600)]

-- provenance: property (well-formedness of the parameter record)
theorem rentalSched25_valid : TaxKernel.Schedule.wf rentalSched25 = true := by decide

def rentalTax25 (grossRent : Int) : Int := rentalSched25.tax Rule.unitDown (pos grossRent)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rentalTax25 12000 = 0 ∧ rentalTax25 800000 = 31520 ∧ rentalTax25 1000000 = 63520

/-- Employee NHIMA contribution (1 % of basic salary), national statutory employment rule, 2025 and 2026.
* National Health Insurance Act No. 2 of 2018 (held `world/B09-southern-africa/zm/law/node7517.txt`):
  - s. 13 (1): "A citizen or established resident who is above eighteen years shall be registered as a member of the Scheme"
  - s. 13 (3): "an employer shall register an employee with the Authority within thirty days"
  - s. 15 (1): "An employer shall pay to the Scheme an employee's contribution consisting of the employer's contribution and the employee's contribution at a prescribed percentage."
  - s. 16 (b): "A citizen or established resident that may be exempted from payment of contributions under the Scheme include— ... (b) an elderly person above the age of 65"
* National Health Insurance (General) Regulations, SI 63 of 2019 (held `R4/fetch/p14/zm_nhi_si63.raw.txt`, sha256 `87fd26fae58e7b62550d9480d4292d69b7fb2501ddb91a85072bbf48de2767af`), reg. 3 (2) & reg. 9 (contributions at Third Schedule rates).
* Official NHIMA Registration Steps reproducing Third Schedule (held `R4/fetch/p14/zm_nhima_reg.html`, sha256 `bb4f529e7aa647a5e640bef496011faee13383f682a034120296f2ca275889e9`): "Employee Payroll Based 1% of Basic Salary Monthly" ("Basic Pay 1% Employee Contribution 1% Employer Contribution"). Fixed statutory rate, unchanged in ZambiaLII legislation index for 2025/2026.
* General rule: mandatory for ordinary resident employees aged 19-65 (`a.age > 18 && a.age ≤ 65`) with `a.wages > 0`, unless opted out by `zmNHIMA1/2 = false` or `w5Contrib = false`; `zmNHIMA1/2 = true` overrides age exemption. When `zmBasicSalary1/2` is supplied, uses `min (pos basic) (pos a.wages)`; when absent, uses `pos a.wages` (same base as employer NHIMA in `ZmGlobal/Social.lean`). -/
def nhimaEmployee (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  let w5 := (c.bool? "w5Contrib").getD true
  let eligible := (c.bool? (if i = 0 then "zmNHIMA1" else "zmNHIMA2")).getD (a.age > 18 && a.age ≤ 65)
  if w5 && eligible && a.wages > 0 then
    let base := match c.int? (if i = 0 then "zmBasicSalary1" else "zmBasicSalary2") with
      | some basic => min (pos basic) (pos a.wages)
      | none => pos a.wages
    divR .halfUp (100 * base) 10000 -- National Health Insurance Act No. 2 of 2018 s. 15 & SI 63/2019 reg. 9 (1 % exact to ngwee; nearest whole Kwacha)
  else 0

/-- Charitable donations to approved or Government-owned Public Benefit Organisations:
ITA Cap. 323 s. 41 (1) & (4) as repealed and replaced by Income Tax (Amendment) Act No. 1 of 2009 s. 6
(held `owners/ZM/law/acts/zm_node3686_ita1_2009.pdf`, sha256 `2564a498f774c20a2466c103ee8c03c4ed2540d7eafc00445fe75440ed0652d0`):
"(4) A deduction in the charge year under this section shall be allowed before a deduction under sections thirty,
thirty-one, thirty-two and thirty six and shall not exceed fifteen per centum of the assessable income of a person
for that charge year." Verified unchanged across all held 2010-2025 Income Tax (Amendment) Acts and ZRA 2025/2026
PAYE & Income Tax guides. Allocates household `charitable` across adults up to each adult's 15 % cap. -/
def applyCharitable (rem : Int) : List Int → List Int × Int
  | [] => ([], 0)
  | inc :: rest =>
    let cap := divR .down (1500 * inc) 10000
    let ded := min (pos rem) cap
    let (rs, d2) := applyCharitable (rem - ded) rest
    ((inc - ded) :: rs, ded + d2)

/-- Persons-with-disability tax credit (2025 & 2026): K7 200 per annum per qualifying individual.
* Income Tax Act Cap. 323 s. 14 (2)-(3) (held `owners/ZM/law/zm_ita_cap323.pdf`, sha256
  `ee9fc06fdd8bf7f88c345fbb26cb6cf7439731ae65114fe8af18d71aa0d950c2`):
  `"In the case of any individual, the charge of tax on any income referred to in subsection (2) shall be abated by the
  amount of a tax credit, pursuant to the Charging Schedule."`
* Charging Schedule para 1 (1) (b) as substituted by Income Tax (Amendment) Act No. 43 of 2021 s. 14 (a) (held
  `R4/fetch/zm9/zm_act_9980.pdf`, sha256 `63634f4422d67e262fb6bbc2e1861f15386759536ed223634394ad0bb42cf33d`, pp. 545-546)
  and amended by Income Tax (Amendment) Act No. 24 of 2022 s. 13 (a) (held `R4/fetch/zm9/zm_act_10830.pdf`, sha256
  `e86eebd91b5ae7cc4987f897afb5106402cae55ad65f750c74b93f61cf6540f8`, p. 539; verified unchanged for 2025 and 2026 across
  Acts 22/2023, 22/2024, 10/2025 and 17/2025):
  `"(b) seven thousand two hundred Kwacha per annum for a person with a disability registered by the Zambia Agency for
  Persons with Disabilities."`
* Non-refundable abatement of that individual's own progressive PIT (does not spill over to spouse's PIT or standalone
  rental turnover tax). Triggered when adult `i` in `c.raw.adults` carries `disabled`, `personWithDisability`, or
  `zapdRegistered` = `true`, or top-level `zmDisabled1` / `zmDisabled2` = `true` (default `false`). -/
def adultIsDisabled (c : HouseholdLine) (i : Nat) : Bool :=
  let topKey := if i = 0 then "zmDisabled1" else if i = 1 then "zmDisabled2" else ""
  let topFlag := if topKey.isEmpty then false else (c.bool? topKey).getD false
  let adultFlag :=
    match c.raw.getObjVal? TaxKernel.K.«adults».name with
    | .ok (.arr xs) =>
      if h : i < xs.size then
        let obj := xs[i]
        let b (k : String) : Bool := match obj.getObjVal? k with | .ok (.bool v) => v | _ => false
        b "disabled" || b "personWithDisability" || b "zapdRegistered"
      else false
    | _ => false
  topFlag || adultFlag

def adultDisabilityCredit (c : HouseholdLine) (i : Nat) (pit : Int) : Int :=
  if adultIsDisabled c i then min 7200 (pos pit) else 0 -- Charging Schedule para 1 (1) (b) (Act 24/2022 s. 13 (a), 2025 & 2026)

/-- ITA Cap. 323 s. 30 (1)-(2), replaced by Act No. 22 of 2024 s. 3 from 1 Jan 2025:
"A loss incurred by a person in a charge year from a source shall be deducted from fifty percent
of the income of the person from the same source on which the loss was incurred."
Held official National Assembly PDF `R4/fetch/zm9/zm_act_12097.pdf` (assent 20 Dec 2024;
record https://www.parliament.gov.zm/node/12097), SHA256
`9f0b2709b915ee4883871c1d63ded9208fc0ca81cef12910d8835065650126a2`.
Applies to 2025 and 2026: Act No. 17 of 2025 s. 4 retains the ordinary same-source restriction.
A net trading loss does not reduce wages from employment. This aggregate input does not represent
positive receipts or carried losses within the trading source; no carry-forward deduction is inferred. -/
def adultAssessableIncome (a : Adult) : Int :=
  pos a.wages + pos a.selfEmployment -- s. 30 (1): distinct employment and trading sources

def totalDisabilityCredit (c : HouseholdLine) : Int :=
  let rawIncs := c.adults.map adultAssessableIncome
  let (tis, _) := applyCharitable (pos c.charitable) rawIncs
  sumInts ((tis.zipIdx).map fun (ti, i) => adultDisabilityCredit c i (personTax ti))

def out (c : HouseholdLine) : Out :=
  -- Pension benefits are exempt under Constitution of Zambia (Amendment) Act No. 2 of 2016 Arts. 188 (2) & 266
  -- (held `owners/ZM/law/acts/zm_node4834_const2_2016.pdf`, sha256 `2953365f...`) and ITA Cap. 323 Second Schedule
  -- Part IV para 7 (b) & (q) as amended by Act No. 43 of 2021 s. 11 (c) (`R4/fetch/zm9/zm_act_9980.pdf`).
  let rawIncs := c.adults.map adultAssessableIncome
  let (tis, charDed) := applyCharitable (pos c.charitable) rawIncs
  let rt := rentalTax25 c.rentalIncome
  let adultPits := tis.map personTax
  let disCr := sumInts ((adultPits.zipIdx).map fun (p, i) => adultDisabilityCredit c i p)
  let itBefore := sumInts adultPits + rt
  let it := itBefore - disCr
  let w5 := (c.bool? "w5Contrib").getD true
  let np := if w5 then sumInts (c.adults.map fun a => napsa.amount a.wages) else 0
  let health := sumInts ((c.adults.zipIdx).map fun (a, i) => nhimaEmployee c i a)
  Out.make c "ZM" "ZMW" it (employeeSocial := np + health)
    (detail := [Out.d "napsa" np, Out.d "nhima" health, Out.d "taxableIncome" (sumInts tis + pos c.rentalIncome), Out.d "taxBeforeCredits" itBefore] ++
      (if disCr > 0 then [Out.d "disabilityTaxCredit" disCr] else []) ++
      (if charDed > 0 then [Out.d "charitableDeduction" charDed] else []) ++
      (if c.rentalIncome ≠ 0 then [Out.d "rentalIncomeTax" rt] else []) ++
      [Out.dStr "note" "Charging Schedule para 2 (1) (c)-(f) as amended by Act 22 of 2023 (unchanged for 2025 by Acts 22/2024 and 10/2025); para 1 (1) (b) K7 200/yr disability credit (Act 24/2022 s. 13 (a)); s. 41 PBO donation deduction <=15 % (Act 1/2009); rental turnover tax para 5 (e) (Act 22/2024)"])
    (unsupported := (if c.capitalGains ≠ 0 then ["Zambia levies no general capital gains tax (ITA Cap. 323 ss. 14, 17); transfers of Zambian land/buildings and unlisted domestic shares are taxed separately at 8 % under the Property Transfer Tax Act Cap. 340 (disposals / securitiesTrades)"] else []) ++
      (if c.pensionContributions ≠ 0 then ["employee contributions to approved pension funds (ITA Cap. 323 s. 37 (1)) are not deductible from employment income from 1 Jan 2018 (Act No. 16 of 2017 s. 5; Act No. 22 of 2024 s. 4)"] else []) ++
      (if c.adults.any (fun a => a.pension > 0) then ["pension income exempt under Constitution of Zambia (Amendment) Act No. 2 of 2016 Arts. 188 (2) & 266 and ITA Cap. 323 Second Schedule Part IV para 7 (b) & (q) (Act 43/2021 s. 11 (c))"] else []) ++
      (if c.charitable ≠ 0 then ["charitable donations deducted up to 15 % of assessable income under ITA Cap. 323 s. 41 (1) & (4) (Act No. 1 of 2009 s. 6); Minister-approved or Government-owned PBO status and no-consideration conditions assumed"] else []) ++
      (if c.rentalIncome ≠ 0 then ["rental income taxed under Charging Schedule para 5 (e) standalone graduated turnover tax (2025: 0 % to K12 000, 4 % to K800 000, 16 % above, Act 22/2024 s. 15 (a) (ii)) on household/partnership gross rent; licensed lodges, movable/intangible asset rentals, and commercial-property 16 % VAT not modelled"] else []) ++
      (if disCr > 0 then ["Charging Schedule para 1 (1) (b) persons-with-disability tax credit (K7 200/yr, Act No. 24 of 2022 s. 13 (a)) applied: registration with the Zambia Agency for Persons with Disabilities (ZAPD) assumed when disability flag is set"] else []) ++
      ["NHIMA employee 1 % (Act No. 2 of 2018 ss. 13, 15, 16; SI 63 of 2019 reg. 9 & Third Schedule per NHIMA guidance): default eligible for resident employees aged 19-65 (zmNHIMA1/2 overrides); uses zmBasicSalary1/2 when supplied else wages",
       "NAPSA contributions do not reduce employment chargeable income: Income Tax (Amendment) Act No. 16 of 2017 s. 5 (from 1 Jan 2018) and Act No. 22 of 2024 s. 4 restrict ITA s. 37 (1) approved-fund deductions to employers; confirmed by ZRA PAYE guidance",
       "Charging Schedule para 1 (1) (b) persons-with-disability tax credit (K7 200/yr, Act No. 24 of 2022 s. 13 (a), unchanged 2025-2026) modelled when adult.disabled / personWithDisability / zapdRegistered or zmDisabled1/2 = true (default false)"])

def country : Country := { code := "ZM", name := "Zambia (charge year 2025)", currency := "ZMW", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

end ZmTax
