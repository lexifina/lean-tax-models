import TaxKernel.World
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `GyTax/Basic.lean` by y2026/tools/pit_copy.py (namespace GyTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Guyana: income tax of a resident individual and the employee's NIS contribution, year of income 2025

Sources (files in `gy/law/`; Global law holds no tax law for Guyana):
* Income Tax Act Cap. 81:01, Laws of Guyana L.R.O. 1/2012 (Ministry of Legal Affairs, mola.gov.gy volume 14 PDF,
  `ITA_cap81-01_mola.pdf`), as amended by the Acts on parliament.gov.gy (scanned gazette copies, OCR checked by eye):
  - Income Tax (Amendment) Act 2025 (No. 2 of 2025, Official Gazette 6 February 2025) s. 1: "deemed to have come into
    operation with respect to and from the year of income commencing on 1st January, 2025"; s. 3 replaces s. 20: "(1)
    ... there shall be allowed the deductions of - (a) one million five hundred and sixty thousand dollars or one third
    of an individual's total income from all sources excluding income subject to withholding taxes under section 39(1)
    (per annum) whichever is greater; (b) one hundred and twenty thousand dollars per annum in respect of any child ...
    under the age of eighteen ... (c) six hundred thousand dollars of income earned from a second job ... (d) six
    hundred thousand dollars of income earned for overtime work"; s. 20(2): where more than one person is entitled to
    (b) "the persons shall elect for one of them". s. 4: s. 36 "twenty eight percent" -> "twenty five percent",
    "two million four hundred thousand dollars" -> "three million one hundred and twenty thousand dollars"; s. 5: s. 36A
    the same threshold and "forty percent" -> "thirty five percent".
  - Income Tax (Amendment) Act 2017 (No. 12 of 2017) s. 7: s. 36 reads "twenty-eight percent of the chargeable income
    for every person less than one million four hundred and forty thousand dollars per annum"; s. 8 inserts s. 36A: "The
    chargeable income of every person, other than a company, in excess of one million, four hundred and forty thousand
    dollars shall be taxed at the rate of forty percent" (thresholds raised by Acts 8/2019, 5/2022, 3/2023, 2/2024).
  - Income Tax (Amendment) Act 2015 (No. 8 of 2015) s. 2: s. 16(1)(k) deduction of "National Insurance contributions by
    employees"; Fiscal Enactments (Amendment) Act 2022 s. 16(1)(l) insurance premiums (not modelled: no input).
  - s. 34(1): "The income of a married woman living with her husband shall be charged as of an individual in her name".
* National Insurance and Social Security Act Cap. 36:01 (mola.gov.gy, L.R.O. 1/2012), Collection of Contributions
  Regulations reg. 17(1): the contribution is "a percentage determined by actuarial calculations and approved by the
  Board" (not printed in the law). Rates from the National Insurance Scheme's own page (official secondary,
  nis.org.gy/information_on_contributions, read 2026-11-20 from the laptop; the build server gets HTTP 406): "a 5.6% deduction from
  the Employee's pay", "ceiling of $280,000.00 per month", effective January 2020; compulsory "between the ages of
  sixteen (16) and sixty- (60) years".
-/

namespace GyTax26
open TaxKernel

/-- s. 36 (25 % up to 3,120,000 of chargeable income) and s. 36A (35 % on the excess), graduated reading. -/
-- Y2026 (builder 2): Act No. 3 of 2026 s. 2 (c), (d): ss. 36, 36A 3,360,000
def sched : Schedule := Schedule.ofList [(0, 2500), (3360000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/-- s. 20(1)(a): the greater of 1,560,000 and one third of total income. -/
-- Y2026 (builder 2): Act No. 3 of 2026 s. 2 (a), (b), (e): 1,680,000
def basicDeduction (total : Int) : Int := max 1680000 (total / 3)

/-- NIS (official secondary): 5.6 % of monthly pay up to 280,000 a month.
NIS employee rate, 5.6 % (560 bp), and monthly ceiling GYD 280,000: GRA "Tax rates and thresholds" page
(law/gra_income_tax_rates.txt, row Year of Income 2025: "5.6% (maximum of $280,000)"; latest row published, read
13 Dec 2026). Board figures (official secondary), carried to 2026: no 2026 row is published. -/
def nisRateBp : Int := 560
/-- NIS monthly ceiling (see `nisRateBp`). -/
def nisCeilingMonth : Int := 280000

/-- NIS for one month of pay. -/
def nisMonth (m : Int) : Int := divR .down (nisRateBp * min (pos m) nisCeilingMonth) 10000

structure Person where
  nis : Int
  total : Int
  chargeable : Int
  tax : Int

def person (a : Adult) (kids : Int) (secondJob overtime : Int) : Person :=
  let w := pos a.wages
  let nis := if a.age ≥ 16 && a.age < 60 then perPeriod 12 nisMonth w else 0
  let total := w + pos a.selfEmployment
  let ded := basicDeduction total + 120000 * kids + min 600000 (pos secondJob) + min 600000 (pos overtime) + nis
  let chargeable := pos (total - ded)
  { nis := nis, total := total, chargeable := chargeable, tax := sched.tax Rule.unitDown chargeable }

/-- Rent received (3 Dec 2026). Income Tax Act Cap. 81:01 (Guyana Revenue Authority revision, read 3 Dec 2026)
s. 5 (e): income tax is payable on «rents, royalties, premiums, and any other profits arising from property»;
s. 16 (1): outgoings wholly and exclusively incurred in producing the income are deducted. The household's
`rentalIncome` (net rent) is assessed on the first adult, as the owner, with the other income. -/
def rentToOwner (c : HouseholdLine) : List Adult :=
  c.adults.zipIdx.map fun (a, i) => if i == 0 then { a with selfEmployment := pos a.selfEmployment + pos c.rentalIncome } else a

/-- Income Tax Act Cap. 81:01 s. 20 (1) (b) and s. 20 (2), as substituted by the Income Tax (Amendment) Act 2025
(No. 2 of 2025, Official Gazette 6 February 2025) s. 3 (unchanged for 2026 under the Fiscal Enactments (Amendment)
Act 2026, No. 3 of 2026, Official Gazette 17 February 2026): where more than one person is entitled to the
GYD 120,000 per-child deduction, "the persons shall elect for one of them to receive the deductions". Honours an
explicit `gyChildTo` (1 or 2); otherwise, for a two-adult household with qualifying children, elects the adult whose
claim yields the lower combined income tax (breaking ties by lower combined chargeable income, then the first adult). -/
def electChildTo2 (adults : List Adult) (kids sj ot : Int) (choice : Option Int) : Bool :=
  match adults with
  | [a0, a1] =>
    match choice with
    | some 1 => false
    | some 2 => true
    | _ =>
      if kids ≤ 0 then false
      else
        let p0k := person a0 kids sj ot
        let p10 := person a1 0 0 0
        let p00 := person a0 0 sj ot
        let p1k := person a1 kids 0 0
        let t0 := p0k.tax + p10.tax
        let t1 := p00.tax + p1k.tax
        t1 < t0 || (t1 == t0 && p00.chargeable + p1k.chargeable < p0k.chargeable + p10.chargeable)
  | _ => false

def out (c : HouseholdLine) : Out :=
  let kids : Int := c.childrenUnder 18
  let sj := (c.int? "secondJobIncome").getD 0
  let ot := (c.int? "overtimeIncome").getD 0
  let adults := rentToOwner c
  let to2 := electChildTo2 adults kids sj ot (c.int? "gyChildTo")
  let ps := (List.range adults.length).zip adults |>.map (fun (i, a) =>
    person a (if (i == 0 && !to2) || (i == 1 && to2) then kids else 0) (if i == 0 then sj else 0) (if i == 0 then ot else 0))
  let unsup :=
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.capitalGains ≠ 0 then
      ["interest and dividends (withholding s. 39) and gains (Capital Gains Tax Act) not modelled"] else []) ++
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["self-employed: NIS 12.5 % and presumptive/minimum tax (ss. 28A, 37A) not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions not modelled"] else [])
  Out.make c "GY" "GYD" (sumInts (ps.map (·.tax))) (employeeSocial := sumInts (ps.map (·.nis)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.chargeable))), Out.d "nis" (sumInts (ps.map (·.nis))),
      Out.dStr "note" "2026 income tax: s.20(1)(a) greater of GYD 1,680,000 and one third of eligible total income; s.36 and s.36A 25% to GYD 3,360,000 of chargeable income and 35% above; other deductions are subject to model limitations"])
    (unsupported := unsup ++ ["NIS rate and ceiling are Board figures (official secondary, nis.org.gy), not statute",
      "life and medical insurance premiums (s. 16(1)(l)) not modelled", "wages assumed paid evenly over 12 months (NIS ceiling is monthly)"])

-- Y2026 (builder 2): year 2026; the 1.x guards at the 2026 amounts
def country : Country := { code := "GY", name := "Guyana (Income Tax Act Cap. 81:01 as amended 2025)", currency := "GYD", year := "2026", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- s. 36: 780,000 at the 3,120,000 threshold; one third of income overtakes 1,560,000 at 4,680,000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax Rule.unitDown 3120000 = 780000
#guard sched.tax Rule.unitDown 4120000 = 1106000
#guard basicDeduction 4680000 = 1680000
#guard basicDeduction 6000000 = 2000000
#guard nisMonth 280000 = 15680
#guard nisMonth 500000 = 15680
#guard electChildTo2 [{ age := 45, wages := 3000000 }, { age := 45, wages := 0 }] 1 0 0 none = false
#guard electChildTo2 [{ age := 45, wages := 0 }, { age := 45, wages := 3000000 }] 1 0 0 none = true
#guard electChildTo2 [{ age := 45, wages := 6000000 }, { age := 45, wages := 3000000 }] 1 0 0 none = false
#guard electChildTo2 [{ age := 45, wages := 3000000 }, { age := 45, wages := 6000000 }] 1 0 0 none = true
#guard electChildTo2 [{ age := 45, wages := 0 }, { age := 45, wages := 3000000 }] 1 0 0 (some 1) = false
#guard electChildTo2 [{ age := 45, wages := 3000000 }, { age := 45, wages := 0 }] 1 0 0 (some 2) = true

/- Exact-value pins of the 2026 literals (O8, 13 Dec 2026). Expected values by hand from the law:
s. 20 (1) (a) basic deduction max(1,680,000, total/3) (Act 3/2026 s. 2); s. 20 (1) (b) 120,000 per child under 18,
(c) second job up to 600,000, (d) overtime up to 600,000 (Act 2/2025 s. 3, unchanged by Act 3/2026); s. 36 25 % to
3,360,000; NIS 5.6 % of pay up to 280,000 a month, ages 16 to 60 (official secondary, see `nisMonth`).
Adult 40, wages 4,567,890: months 380,658 x 6 and 380,657 x 6, all over the ceiling, NIS 12 x 15,680 = 188,160;
one third 1,522,630 < 1,680,000.
* 2 children: deduction 1,680,000 + 240,000 + 188,160 = 2,108,160; chargeable 2,459,730; tax 25 % = 614,932.5 -> 614,932.
* second job 712,345 (capped 600,000), no child: 1,680,000 + 600,000 + 188,160 = 2,468,160; chargeable 2,099,730.
* overtime 654,321 (capped 600,000): the same 2,099,730.
* NIS ages: 15 -> 0; 16 -> 188,160; 59 -> 188,160; 60 -> 0.
* NIS month 279,999: 560 x 279,999 / 10,000 = 15,679.94 -> 15,679 (below the ceiling). -/
-- provenance: statute (Income Tax Act Cap. 81:01 s. 20 (1) (a)-(d), s. 36, as amended by Act 2/2025 s. 3 and Act 3/2026 s. 2; hand arithmetic above)
#guard (person { age := 40, wages := 4567890 } 2 0 0).nis = 188160
#guard (person { age := 40, wages := 4567890 } 2 0 0).chargeable = 2459730
#guard (person { age := 40, wages := 4567890 } 2 0 0).tax = 614932
#guard (person { age := 40, wages := 4567890 } 0 712345 0).chargeable = 2099730
#guard (person { age := 40, wages := 4567890 } 0 0 654321).chargeable = 2099730
-- provenance: independent (NIS Board figures, official secondary: GRA rates page and nis.org.gy "between the ages of sixteen (16) and sixty- (60) years"; hand arithmetic above)
#guard ([15, 16, 59, 60].map fun g => (person { age := g, wages := 4567890 } 0 0 0).nis) = [0, 188160, 188160, 0]
#guard nisMonth 279999 = 15679
#guard nisRateBp = 560 ∧ nisCeilingMonth = 280000
/- s. 20 (1) (b) "under the age of eighteen": children aged 17 and 18, one qualifies. Deduction 1,680,000 + 120,000 +
188,160 = 1,988,160; chargeable 2,579,730; tax 25 % = 644,932.5 -> 644,932. -/
-- provenance: statute (Income Tax Act Cap. 81:01 s. 20 (1) (b) as substituted by Act 2/2025 s. 3; hand arithmetic above)
#guard (out { id := "t", year := 2026, adults := [{ age := 40, wages := 4567890 }], children := [{ age := 17 }, { age := 18 }] }).incomeTax = 644932

end GyTax26
