import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `GdTax/Basic.lean` by y2026/tools/pit_copy.py (namespace GdTax26); the
-- 2026 parameters and explicit nonresident PIT boundary are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Grenada: income tax of a resident individual and the employee's National Insurance contribution, 2025

Sources (Laws of Grenada, laws.gov.gd, answered only from the laptop; files in `gd/law/`):
* Income Tax Act Cap. 149, 2010 Continuous Revised Edition (PDF of 2016-01-13, amended to Act 2 of 2010):
  s. 13: "Any income accrued to a married woman ... shall be charged to tax in her own name"; s. 42A(1): "there shall
  be allowed as a deduction the amount of assessable income accruing to that individual from all sources not exceeding
  sixty thousand dollars"; s. 56 and the Fifth Schedule (rates); s. 128 (rates and Schedules varied by order).
* S.R.O. 1 of 2014 (Income Tax (Amendment) Order 2014, gazetted 7 January 2014) para. 3: s. 42A "sixty thousand
  dollars" -> "thirty six thousand dollars"; para. 5: Fifth Schedule "(a) Individual: The first $24,000.00 or less of
  chargeable income ... 15%; Any amount in excess of the first $24,000.00 of chargeable income 30%".
* S.R.O. 2 of 2017 (in force 1 January 2017): Fifth Schedule para. (a) "15%" -> "10%".
* S.R.O. 25 of 2018 (in force 1 January 2019): Fifth Schedule "30%" -> "28%" "wherever it appears".
* Income Tax (Amendment) Acts 15/2012, 41/2013, 22/2014, 12/2015, 27/2015, 43/2015, 8/2016, 1/2017 read: none changes
  s. 42A or the individual rates. No later income-tax Act or Order is listed for 2018-2025 on laws.gov.gd.
* National Insurance (Collection of Contributions) Regulations (Cap. 205) Schedule, as amended by S.R.O. 43 of 2023
  (in force 1 January 2024): Part II (the employee's rows: "Employees who have attained the age of 60 years | Nil")
  "January 1, 2025 | 6% of employees' earnings not exceeding the maximum insurable earnings under Part III"; Part III
  "January 1, 2024 | $1,200 per week or $5,200 per month". (Part I, 7 % from 2025, read as the employer's rows.)
* Principal Collection of Contributions Regulations, Cap. 205, Schedule Part II (official Cap. 205 copy):
  "Employees under the age of 16 years | Nil" and "Employees who have attained the age of 60 years | Nil".
  Official copy: https://laws.gov.gd/index.php/chapters/n-203-216/1319-cap205-national-insurance-act/download ;
  sha256 78d91048fb5607b91d4e53bcd8002482bffd483ebd473f790aac04e49d49294f (retrieved 2026-11-26).
  S.R.O. 43 of 2023: https://laws.gov.gd/index.php/s-r-o/633-sr-o-43-of-2023-national-insurance-collection-of-contributions-amendment-no-2-regulations-2023/download ;
  sha256 e4e1f4dfd9d6c43c936b4c555790bead2577a68ebfbeeca4bce783bc9b86ec75 (gazetted 2023-12-19).
* Income Tax (Amendment) Act 1/2017, s. 3, deemed effective 1 January 2017: s. 25(1)(gg) exempts
  "any pension income payable to a member of an approved pension fund in accordance with section 48";
  s. 25(1)(hh) exempts "any income accrued to a person as a result of his or her years of employment by way of
  pension or a lump sum payment". Section 2 defines pension income for an approved fund. Cap. 149 s. 29(1)(f)
  includes "annuities and other periodic receipts". The undifferentiated adult `pension` input covers occupational,
  private and state receipts; its taxable character is not computed without the source facts.
  Official amendment: https://laws.gov.gd/index.php/acts/871-act-1-of-2017-income-tax-amendment/download ;
  sha256 48599590844e7e2b09aa1ec106df8d809a211de83421cf513a396052a14045ae (retrieved 2026-11-26).
-/

namespace GdTax26
open TaxKernel

/-- Fifth Schedule para. (a) as amended by S.R.O. 1/2014, 2/2017, 25/2018: 10 % on the first 24,000, 28 % above. -/
def sched : Schedule := Schedule.ofList [(0, 1000), (24000, 2800)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

def allowance : Int := 36000

/-- Employee's NI contribution for one month: 6.25 % to 5,200 (Part II row "January 1, 2026: 6.25 %", Part III). -/
-- Y2026: 600 -> 625 (S.R.O. 43 of 2023 Part II, from 1 January 2026)
def niMonth (m : Int) : Int := divR .down (625 * min (pos m) 5200) 10000

structure Person where
  ni : Int
  chargeable : Int
  tax : Int

def person (a : Adult) : Person :=
  let w := pos a.wages
  let ni := if a.age < 16 then 0 else if a.age < 60 then perPeriod 12 niMonth w else 0
  let assessable := w + pos a.selfEmployment
  let chargeable := pos (assessable - allowance)
  { ni := ni, chargeable := chargeable, tax := sched.tax Rule.unitDown chargeable }

/-- A stated nonresident's income remains uncomputed until source and charging route are known.
Official Income Tax Act Cap. 149 (2010 Continuous Revised Edition, PDF created 13 January 2016),
https://laws.gov.gd/index.php/chapters/i-144-155/1240-cap149-income-tax-act/download,
SHA-256 6c0ddb7be452ece394912123d37858d80cc9049036779f1aaef9f1ad7abd80d5:
s. 42A(1) says “an individual, who is resident in Grenada”; s. 7(5) removes a
nonresident's nonbusiness income from ordinary assessable income; s. 8(b) requires
a source in Grenada; s. 10(1)(a) identifies employment exercised in Grenada.
An explicit adult.resident=false is an input fact, not a finding of source or WHT class.
No statutory deduction, rate or nonresident withholding amount is entered here. -/
def hasExplicitNonresidentIncome (c : HouseholdLine) : Bool :=
  let rawAdults := TaxKernel.K.«adults».arr c.raw
  c.adults.zipIdx.any fun (a, i) =>
    (a.wages > 0 || a.selfEmployment > 0) &&
    !(TaxKernel.K.«resident».bool (rawAdults.getD i Lean.Json.null) true)

/-- An explicit income-tax nonresident flag does not decide employed NI coverage.
Official National Insurance Act Cap. 205, 2010 Continuous Revised Edition PDF
(created 13 January 2016, modified 17 May 2021),
https://laws.gov.gd/index.php/chapters/n-203-216/1319-cap205-national-insurance-act/download,
SHA-256 78d91048fb5607b91d4e53bcd8002482bffd483ebd473f790aac04e49d49294f:
s. 24(1) requires a person “being registered in the prescribed manner” who
has fulfilled prescribed domicile/residence or outside-Grenada employment conditions;
s. 26(2) concerns wages of “every insured person employed by him or her”.
Persons Abroad Regulations S.R.O. 9/1983 reg. 3 requires a Grenada business-place
employer and ordinary Grenada residence for a continuation of employment abroad.
Tax residence alone proves neither insurance nor exemption; the charge is uncomputed. -/
def hasExplicitUnknownEmployedNI (c : HouseholdLine) : Bool :=
  let rawAdults := TaxKernel.K.«adults».arr c.raw
  c.adults.zipIdx.any fun (a, i) =>
    a.wages > 0 && !(TaxKernel.K.«resident».bool (rawAdults.getD i Lean.Json.null) true)

def personForResidence (a : Adult) (isResident : Bool) : Person :=
  let p := person a
  if isResident then p else { p with ni := 0, chargeable := 0, tax := 0 }

/-- Rent received (3 Dec 2026). Income Tax Act Cap. 149 (laws.gov.gd) s. 29 (1): «the assessable income of any
person shall include the gains or profits from or by way of ... (c) rentals and royalties»; s. 34 (a): «the rental
payable by the lessee, tenant or occupier of any property»; s. 36: expenses of producing the income are deducted.
The household's `rentalIncome` (net rent) is assessed on the first adult, as the owner, with the other income. -/
def rentToOwner (c : HouseholdLine) : List Adult :=
  c.adults.zipIdx.map fun (a, i) => if i == 0 then { a with selfEmployment := pos a.selfEmployment + pos c.rentalIncome } else a

def out (c : HouseholdLine) : Out :=
  let rawAdults := TaxKernel.K.«adults».arr c.raw
  let ps := (rentToOwner c).zipIdx.map fun (a, i) =>
    -- 2026-11-30: Income Tax Act Cap. 149 s. 7(5): a non-resident's income from a source other than a business "shall not
    -- form part of the assessable income"; s. 51(1): a person engaged in a business in Grenada paying "to a non-resident person
    -- employment income" deducts tax "at the rate specified in the third Schedule" (para. 3: "fifteen per cent of every dollar").
    -- So a non-resident's Grenada wages bear 15 % (employer taken as a Grenada business); NI stays uncomputed.
    if TaxKernel.K.«resident».bool (rawAdults.getD i Lean.Json.null) true then personForResidence a true
    else { personForResidence a false with tax := divR .down (1500 * pos a.wages) 10000 }
  let unsup :=
    (if c.adults.zipIdx.any (fun (a, i) => a.wages > 0 && !(TaxKernel.K.«resident».bool (rawAdults.getD i Lean.Json.null) true)) then
      ["nonresident wages: 15 % under Cap. 149 ss. 7(5), 51(1) and the Third Schedule para. 3 (Grenada business employer assumed; treaty rates under s. 50(5) not applied)"] else []) ++
    (if hasExplicitNonresidentIncome c then ["income tax for an individual marked nonresident is not computed for self-employment: Income Tax Act Cap. 149 ss. 7(5), 8(b) and 10(1)(a) require Grenada-source and charging-route facts, while s. 42A(1) reserves the statutory deduction for residents; annual wages or trade income do not establish the nonresident charge"] else []) ++
    (if hasExplicitUnknownEmployedNI c then ["employed National Insurance for an adult marked nonresident is not computed: National Insurance Act Cap. 205 ss. 24(1), 26(2) require insured-person status; income-tax residence does not establish registration, prescribed ordinary residence, work location or an outside-employment exception"] else []) ++
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.capitalGains ≠ 0 then
      ["interest, dividends and gains not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pension source classification not modelled; approved-fund and employment-years pensions exempt under s. 25(1)(gg),(hh), Act 1/2017, while other periodic receipts may be assessable under s. 29(1)(f); pension amount left out of computed income tax"] else []) ++
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["self-employed NI is reported as a separate Global 2300 charge, outside this legacy PIT line"] else [])
  Out.make c "GD" "XCD" (sumInts (ps.map (·.tax))) (employeeSocial := sumInts (ps.map (·.ni)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.chargeable))), Out.d "ni" (sumInts (ps.map (·.ni))),
      Out.dStr "note" "individual taxation (s. 13); s. 42A deduction 36,000 (SRO 1/2014); 10 % to 24,000, 28 % above (SROs 1/2014, 2/2017, 25/2018); NI employee 6.25 % to 5,200/month (SRO 43/2023, from 1.1.2026)"])
    (unsupported := unsup ++ ["NI Part I/II read as employer/employee rows from their content (principal Regulations' headings not read)",
      "wages assumed paid evenly over 12 months (NI ceiling is monthly)"])

def country : Country := { code := "GD", name := "Grenada (Income Tax Act Cap. 149 as varied by order)", currency := "XCD", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax Rule.unitDown 24000 = 2400
#guard sched.tax Rule.unitDown 34000 = 5200
-- Y2026: 6.25 % of 5,200 = 325
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard niMonth 5200 = 325
#guard niMonth 9000 = 325
#guard (person { age := 15, wages := 60000 }).ni == 0
#guard (person { age := 16, wages := 60000 }).ni > 0
#guard (person { age := 60, wages := 60000 }).ni == 0

end GdTax26
