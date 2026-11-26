import ZaTax.Basic

/-! # South Africa 2026: normal tax on individuals, 2027 year of assessment (1 March 2026 - 28 February 2027)

The tax year holding most of 2026 (ten months) is the 2027 year of assessment (PLAN.md; the 2025 model is the 2026
year). Research (pit): SARS, Rates of Tax for Individuals (official secondary, as the 2025
model), 2027 year announced 25 February 2026: "Not exceeding R245 100 | 18% of taxable income | 245 101 - 383 100 |
44 118 + 26% of taxable income above 245 100"; rebates R17 820 / R9 765 / R3 249 (2026 year: R17 235 / R9 444 /
R3 145). Income Tax Act 1962 s. 5 (2), s. 6 (2); the Rates and Monetary Amounts Act 2026 text was not read.
Not read for 2027: the interest exemption (R23 800 / R34 500), the UIF earnings ceiling (R212 544) and the dividends
tax rate: the 2026-year values are kept and flagged. -/

namespace ZaGlobal.Y2026.Pit
open TaxKernel

/-- s. 5 rate table for the 2027 year (SARS). -/
def sched26 : Schedule :=
  Schedule.ofList [(0, 1800), (245100, 2600), (383100, 3100), (530200, 3600), (695800, 3900), (887000, 4100), (1878600, 4500)]

/- SARS's cumulative amount at each band start equals the band sum. -/
#guard [(245100, 44118), (383100, 79998), (530200, 125599), (695800, 185215), (887000, 259783), (1878600, 666339)].all
  fun p => sched26.tax Rule.unitDown p.1 == p.2

def primary26 : Int := 17820
def secondary26 : Int := 9765
def tertiary26 : Int := 3249
def rebate26 (age : Nat) : Int :=
  primary26 + (if age ≥ 65 then secondary26 else 0) + (if age ≥ 75 then tertiary26 else 0)

def personTax26 (age : Nat) (ti : Int) : Int := pos (sched26.tax Rule.unitDown (pos ti) - rebate26 age)

/- Tax thresholds 2027 (SARS: R99 000, R153 250, R171 300) and the 2026-year ones (R95 750, ...). -/
#guard personTax26 40 99000 = 0 ∧ personTax26 40 99006 > 0
#guard personTax26 65 153250 = 0 ∧ personTax26 65 153256 > 0
#guard personTax26 75 171300 = 0 ∧ personTax26 75 171306 > 0
#guard ZaTax.personTax 40 99000 > 0
/- R500 000 of taxable income, age 40: 2027 year 79 998 + 116 900 x 31 % - 17 820; 2026 year 77 362 + 129 500 x 31 %
- 17 235. -/
#guard personTax26 40 500000 = 79998 + 36239 - 17820
#guard ZaTax.personTax 40 500000 = 77362 + 40145 - 17235

def out26 (c : Canon) : Out :=
  let n : Int := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let tis := (c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    (a.age, ZaTax.personTI a (share c.interest i) (share c.rentalIncome i))
  let it := sumInts (tis.map fun (age, ti) => personTax26 age ti)
  let dt := divR .down (ZaTax.dividendsTaxRate * c.dividends) BP
  let ss := sumInts (c.adults.map fun a => ZaTax.uif.amount a.wages)
  Out.make c "ZA" "ZAR" it (surtaxes := [("dividendsTax", dt)]) (employeeSocial := ss)
    (detail := [Out.d "taxableIncome" (sumInts (tis.map (·.2))),
      Out.d "taxBeforeCredits" (sumInts (tis.map fun (_, ti) => sched26.tax Rule.unitDown (pos ti)))])
    (unsupported := (if c.capitalGains ≠ 0 then ["capital gains (Eighth Schedule inclusion and annual exclusion) not modelled"] else []) ++
      (if c.pensionContributions ≠ 0 then ["retirement-fund contribution deduction (s. 11F) not modelled"] else []) ++
      ["medical scheme fees tax credit (s. 6A/6B): no contract input",
       "2027 year of assessment: rate table and rebates from SARS's published tables (official secondary); the 2026 Rates and Monetary Amounts Act text was not read",
       "2027 year: interest exemption (R23 800 / R34 500), UIF ceiling (R212 544) and dividends tax rate (20 %) not read for 2027; 2026-year values kept"])

def k26 : Country :=
  { ZaTax.country with
    name := "South Africa (2027 year of assessment)", year := "2026", compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "2027 year of assessment (1.3.2026-28.2.2027): SARS Rates of Tax for Individuals (official secondary; announced 25.2.2026): 18 % to R245 100 ... 45 % above R1 878 600; rebates R17 820 / R9 765 / R3 249 (Income Tax Act s. 5 (2), 6 (2)); Rates and Monetary Amounts Act 2026 not read; interest exemption, UIF ceiling and dividends tax rate kept from the 2026 year (not read)"

def h1 : Canon := { id := "h", adults := [{ age := 40, wages := 500000, selfEmployment := 0, pension := 0 }] }
#guard (k26.computeWith [] h1).incomeTax = 98417
#guard (ZaTax.country.computeWith [] h1).incomeTax = 100272

end ZaGlobal.Y2026.Pit
