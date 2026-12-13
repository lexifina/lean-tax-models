import TaxKernel.World
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `BbTax/Basic.lean` by y2026/tools/pit_copy.py (namespace BbTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Barbados: income tax of a resident individual and National Insurance (employee), income year 2025

Sources (files in `bb/law/`; Global law's Barbados corpus has no Income Tax Act):
* Income Tax Act Cap. 73, L.R.O. 2007 consolidation (Barbados Revenue Authority, bra.gov.bb "Income Tax Act" page;
  the Supreme Court's copy `IncomeTaxCAP073.pdf` is the same edition) and the amending Acts listed on that page (text
  layers): 2009-6, 2010-11/13/15, 2011-11/26, 2012-26, 2013-17/18, 2014-15, 2015-16/22/23, 2016-19, 2018-4/37/54,
  2020-10/16, 2024-15, 2025-30.
  - s. 38B(1)(a)(iv): "the amount of $25 000 in respect of income year 2007 and subsequent income years"; (b) "60 years
    of age or over and in receipt of a pension, the amount of $40 000"; (c) "an individual whose spouse during the year
    had no income ... $3 000"; (d) child deduction "repealed" "With effect from 1st July, 2019" (Act 2020-10 s. 5).
  - Income year 2026 (BRA Policy Note "Reduction in Personal Income Tax Rates", April 2026, law/bra_pn_pit_rates_2026.pdf):
    "Above $25,000 but not more than $75,000 11.5%", "Over $75,000 27.5%" (gross income; i.e. 11.5 % / 27.5 % of
    taxable income at 50,000 after the 25,000 allowance). Earlier text, superseded for 2026:
  - s. 42(1) as amended by Act 2020-10 s. 6: "(j) with effect from 1st July, 2019 and the income years thereafter 12.5
    percent of every complete dollar of taxable income up to $50 000; (k) ... (ii) 1st January, 2020 and the income
    years thereafter, 28.5 per cent of every complete dollar of taxable income above $50 000"; s. 42(2): "where the tax
    ... is less than $1, no tax is payable".
  - s. 30(1)(a) (employee's NIS deduction) "Repealed by 1992-28": employee contributions are not deductible.
  - s. 65D reverse tax credit: (1)(e) (Act 2020-10 s. 10) "for income year 2018 and subsequent income years earns less
    than $25 000 annually but not more than $2083 monthly"; amount (2)(c) as replaced by Act 2015-16: "for the income
    year 2013 to the income year 2016, the amount of $650" - no amount is enacted for 2017 onwards in the Acts read
    (FINDINGS: credit 0 in the model, flagged).
  - s. 65G (Act 2020-10 s. 11) compensatory income credit for an employed individual who "earns more than $25 000
    annually but not more than $35 000 annually": "a credit in the amount of up to $1 250 calculated at the prescribed
    rate of their taxable income" (the prescribed rate was not found: input `bbCicRateBp`, default 0, flagged).
* National Insurance and Social Security Act Cap. 47: contribution rates and ceilings are set by regulations not in the
  L.R.O. 2007 copy. Official secondary: National Insurance and Social Security Service, "Contribution Rates & Earnings
  Ceilings" (nis.gov.bb, read 2026-11-20 from the laptop; the build server gets 403): private-sector employees "R": employee 6.75 %
  national insurance + 2.00 % non-contributory + 0.75 % unemployment + 0.50 % training levy + 1.00 % health service
  contribution = 11.00 %; ceiling 2025 "1219.00" weekly, "5280.00" monthly; Catastrophe Fund 0.1 % of insurable
  earnings, replaced "from April 1, 2025" by the Resilience and Regeneration Fund at 0.25 % "calculated on gross
  earnings".
-/

namespace BbTax26
open TaxKernel

/-- s. 42(1)(j),(k) as changed for income year 2026 (BRA policy note): 11.5 % to 50,000, 27.5 % above (every complete dollar). -/
-- Y2026 (builder 2): BRA policy note, income year 2026: 11.5 % / 27.5 %
def sched : Schedule := Schedule.ofList [(0, 1150), (50000, 2750)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

def taxOf (taxable : Int) : Int :=
  let t := sched.tax Rule.unitDown taxable
  if t < 1 then 0 else t

/-- NIS employee contribution for one month of pay `m` (income year 2026; National Insurance and Social Security Act
    Cap. 47, NIS Contribution Rates & Earnings Ceilings, nis.gov.bb): 11 % to the BBD 5,360 monthly ceiling (effective
    1 January 2026), plus 0.25 % Resilience and Regeneration Fund on gross earnings (effective 1 April 2025). In ten-thousandths of BBD. -/
def nisMonthCents (_i : Nat) (m : Int) : Int :=
  let ins := min (pos m) 5360
  1100 * ins + 25 * pos m

/-- s. 65G compensatory income credit, income year 2026 (BRA Policy Note OGC No. 002/2026, April 2026): employed
    individuals who "earn $25,001 up to a maximum of $50,000 annually"; credit "a maximum of $2,875.00". -/
def cicLow : Int := 25000
def cicHigh : Int := 50000
def cicMax : Int := 2875

structure Person where
  nis : Int
  taxable : Int
  tax : Int

def person (a : Adult) (spouseNoIncome : Bool) (_cicRate : Int) : Person :=
  let w := pos a.wages
  let nisC := if a.age ≥ 16 then perPeriodIdx 12 (fun i m => nisMonthCents i m) w else 0
  let assessable := w + pos a.selfEmployment + pos a.pension
  let allowance := (if a.age ≥ 60 && a.pension > 0 then 40000 else 25000) + (if spouseNoIncome then 3000 else 0)
  let taxable := pos (assessable - allowance)
  let tax := taxOf taxable
  -- Y2026 (O3b, LAW_FIX): s. 65G compensatory income credit as stated in BRA Policy Note OGC No. 002/2026: income
  -- limit "increased from $35,000 to $50,000" (income year 2025 on), "with effect from income year 2026, the CIC
  -- credit will be a maximum of $2,875.00", refunded "up to a maximum of the tax they paid"; not for "self-employed
  -- persons" (modelled), "persons in receipt of income from goods and services" and "directors" (not modelled).
  let cic := if w > cicLow && w ≤ cicHigh && a.selfEmployment == 0 then min cicMax tax else 0
  { nis := divR .halfUp nisC 10000, taxable := taxable, tax := pos (tax - cic) }

def out (c : HouseholdLine) : Out :=
  let cic := (c.int? "bbCicRateBp").getD 0
  let inc (a : Adult) : Int := a.wages + a.selfEmployment + a.pension
  let ps : List Person :=
    match c.adults with
    | [a, b] => [person a (c.married && inc b == 0) cic, person b (c.married && inc a == 0) cic]
    | l => l.map (fun a => person a false cic)
  let unsup :=
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then
      ["interest (withholding s. 48B), rents and gains not modelled; dividends of a resident company bear the 15 % withholding of s. 65 (4A) on a line of their own (final, s. 48C)"] else []) ++
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["self-employed NIS (17.00 %) not modelled"] else []) ++
    (if c.adults.any (fun a => a.wages > 0 && a.wages < 25000) then ["s. 65D reverse tax credit: no amount enacted for 2017 onwards in the Acts read (model: 0)"] else []) ++
    (if c.adults.any (fun a => a.wages > cicLow && a.wages ≤ cicHigh) then ["s. 65G compensatory income credit (BRA Policy Note OGC 002/2026): directors and persons with income from goods and services are not entitled (not modelled: credit given to every employee in the band)"] else []) ++
    (if c.adults.any (fun a => a.age ≥ 65) then ["NIS at pensionable age (class E: 0.50 %) not modelled: the pensionable age was not read"] else [])
  Out.make c "BB" "BBD" (sumInts (ps.map (·.tax))) (employeeSocial := sumInts (ps.map (·.nis)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.taxable))), Out.d "nis" (sumInts (ps.map (·.nis))),
      Out.dStr "note" "individual taxation; s. 38B allowance 25,000 (40,000 pensioners 60+, +3,000 spouse without income); s. 42 11.5 %/27.5 % at 50,000 (income year 2026); s. 65G credit to 50,000 wages (max 2,875); NIS class R 11 % to 5,360/month + 0.25 % Resilience and Regeneration Fund on gross earnings (nis.gov.bb)"])
    (unsupported := unsup ++ ["NIS rates and ceiling: official secondary (nis.gov.bb), regulations not reached",
      "wages assumed paid evenly over 12 months (NIS is monthly)"])

-- Y2026 (builder 2): year 2026, and the 1.x guards at the 2026 rates
def country : Country := { code := "BB", name := "Barbados (Income Tax Act Cap. 73)", currency := "BBD", year := "2026", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxOf 50000 = 5750
#guard taxOf 60000 = 8500
#guard taxOf 7 = 0
#guard nisMonthCents 0 5360 = 5896000 + 134000
#guard nisMonthCents 5 10000 = 5896000 + 250000

-- provenance: statute (BRA Policy Note "Reduction in Personal Income Tax Rates", April 2026, rates 11.5 % to 50,000
-- taxable and 27.5 % above; worked by hand: 35,000 * 11.5 % = 4,025; 50,000 * 11.5 % = 5,750 + 25,000 * 27.5 % = 6,875,
-- total 12,625)
#guard taxOf 35000 = 4025
#guard taxOf 75000 = 12625
-- provenance: statute (Cap. 73 s. 38B(1)(a)(iv) allowance 25,000 and (c) +3,000 spouse without income; 2026 rates.
-- wages 60,000: taxable 35,000, tax 4,025; with spouse allowance taxable 32,000, tax 32,000 * 11.5 % = 3,680)
#guard (person { age := 40, wages := 60000 } false 0).tax = 4025
#guard (person { age := 40, wages := 60000 } true 0).taxable = 32000
#guard (person { age := 40, wages := 60000 } true 0).tax = 3680
-- provenance: statute (Cap. 73 s. 38B(1)(b) "60 years of age or over and in receipt of a pension, the amount of $40 000":
-- pension 50,000 at 60 -> taxable 10,000, tax 1,150; at 59 -> allowance 25,000, taxable 25,000, tax 2,875; no wages,
-- so no s. 65G credit)
#guard (person { age := 60, pension := 50000 } false 0).tax = 1150
#guard (person { age := 59, pension := 50000 } false 0).tax = 2875
-- provenance: statute (BRA Policy Note OGC No. 002/2026: "Individuals who earn $25,001 up to a maximum of $50,000
-- annually will be entitled to the CIC", maximum "$2,875.00" from income year 2026, refund up to the tax paid;
-- self-employed not entitled. wages 50,000: taxable 25,000, tax 2,875, credit 2,875 -> 0; wages 50,001: no credit,
-- tax 25,001 * 11.5 % = 2,875.115 -> 2,875 (complete dollars); wages 45,000 + self-employment 1,000: taxable 21,000,
-- tax 2,415, no credit; wages 25,001 + pension 10,000: taxable 10,001, tax 1,150, credit -> 0; wages 25,000 +
-- pension 10,000: taxable 10,000, tax 1,150, not above 25,000 so no credit)
#guard (person { age := 40, wages := 50000 } false 0).tax = 0
#guard (person { age := 40, wages := 50001 } false 0).tax = 2875
#guard (person { age := 40, wages := 45000, selfEmployment := 1000 } false 0).tax = 2415
#guard (person { age := 40, wages := 25001, pension := 10000 } false 0).tax = 0
#guard (person { age := 40, wages := 25000, pension := 10000 } false 0).tax = 1150
-- provenance: official-example (nis.gov.bb Contribution Rates page, read 2026-12-13: class "R" employee 11.00 %,
-- monthly ceiling 2026 5,360.00, Resilience & Regeneration 0.25 % on gross; under 16 not insured in class R.
-- wages 123,456 = 10,288 a month: 11 % * 5,360 = 589.60 + 0.25 % * 10,288 = 25.72 -> 615.32 * 12 = 7,383.84 -> 7,384;
-- wages 60,000 = 5,000 a month: 11.25 % * 60,000 = 6,750; age 15 -> 0)
#guard (person { age := 40, wages := 123456 } false 0).nis = 7384
#guard (person { age := 16, wages := 60000 } false 0).nis = 6750
#guard (person { age := 15, wages := 60000 } false 0).nis = 0

end BbTax26
