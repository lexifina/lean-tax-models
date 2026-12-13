import TaxKernel.World
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `JmTax/Basic.lean` by y2026/tools/pit_copy.py (namespace JmTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Jamaica: income tax (PAYE) and statutory deductions of an employee, year of assessment 2026 (access B)

Sources (files in `jm/law/`):
* The Income Tax Act, Ministry of Justice consolidation (laws.moj.gov.jm, answering 503 on 2026-11-20; Internet Archive
  copy of 2025-02-04 fetched from the laptop, `ITA_moj_wayback_20250204.pdf`, 295 pages, an older scanned consolidation
  whose OCR does not hold the current threshold and rate wording). The annual threshold comes from the tax
  authority's published tables (official secondary); the 25 % and 30 % bands are enacted by Income Tax
  (Amendment) Act 2025 s. 4, quoted below:
* Tax Administration Jamaica, "Payroll Taxes and Statutory Contributions (Employee / Employer)" (PDF created
  2025-04-29), pp. 1-2 only (the worked "Illustrations" that follow were not read): "The threshold was increase from
  $1,500,096 to $1,700,088 on April 1, 2024, and from $1,700,088 to $1,799,376 on April 1, 2025"; Table # 2 (YA 2025):
  "($1,700,088 x 3/12) 425,022", "($1,799,376 x 9/12) 1,349,532", "Effective Threshold - 2025 1,774,554"; Table #5:
  "NIS Contribution 3% ... Gross Emoluments not exceeding $5,000,000"; "NHT Contribution 2% ... Gross Emoluments";
  "Education Tax 2.25% ... Statutory Income"; "PAYE /Income Tax Up to Threshold - 0% Threshold up to $6M -25% ... $6M -
  30% ... Statutory Income"; "Statutory Income ... is the gross emoluments less all allowable deductions"; "Allowable
  deductions may include contributions to NIS, an approved pension fund".
* TAJ, "Individual Income Tax Rates, Threshold and Exemptions 2013-2028" (last updated April 2025): YA 2025 threshold
  1,774,554, age relief 250,040 (65 and over), pension relief 250,040; note: "SI in excess of ... $6M yearly ... is
  taxed at 30%".
-/

namespace JmTax26
open TaxKernel

-- TAJ Payroll Taxes and Statutory Contributions, Table #3 (YA 2026): “Effective Threshold - 2026 1,876,614”; Income Tax (Amendment) Act 2025 s. 4 supplies the 25 % / 30 % statutory-income bands.
-- Y2026 (builder 2): YA 2026 effective threshold 1,799,376 x 3/12 + 1,902,360 x 9/12
def threshold : Int := 1876614
def ageRelief : Int := 250040
def pensionRelief : Int := 250040
/-- NIS employee contribution ceiling on gross emoluments (TAJ payroll table Dec 2025: "Gross Emoluments not exceeding
$5,000,000"). -/
def nisCeiling : Int := 5000000

/-- Statutory income above the threshold at 25 %, above 6,000,000 of statutory income at 30 %. -/
def taxOf (si : Int) (relief : Int) : Int :=
  let lower := pos (min si 6000000 - relief)
  let upper := pos (si - max 6000000 relief)
  divR .down (2500 * lower + 3000 * upper) 10000

structure Person where
  nis : Int
  nht : Int
  edTax : Int
  si : Int
  tax : Int

/-- Contributions to an approved superannuation fund or approved retirement scheme are deducted in computing statutory
income (Income Tax Act s. 44A (1): "any sum paid by any person by way of contribution to an approved retirement scheme
shall ... be allowed to be deducted"; TAJ "Payroll Taxes and Statutory Contributions" (updated April 2025, law/payroll.txt
l. 45): "Allowable deductions may include contributions to NIS, an approved pension fund, an approved retirement
scheme", and its Illustrations: "Statutory Income ($480,000 - ($19,200 + $12,500))", Education Tax "2.25% of Statutory
Income"). Round D2. The Fourth Schedule's limit on deductible contributions was not read: none applied (flagged). -/
def person (a : Adult) (penContrib : Int) : Person :=
  let w := pos a.wages
  let nis := divR .down (300 * min w nisCeiling) 10000
  let nht := divR .down (200 * w) 10000
  let pen := pos a.pension
  let pc := min (pos penContrib) w
  let si := w + pos a.selfEmployment + pen - nis - pc
  let edTax := divR .down (225 * pos (w - nis - pc)) 10000
  let relief := threshold + (if a.age ≥ 65 then ageRelief else 0) + min pen pensionRelief
  { nis := nis, nht := nht, edTax := edTax, si := si, tax := taxOf si relief }

def out (c : HouseholdLine) : Out :=
  -- the household's pension contributions are the first adult's (contract field; one contributor)
  let ps := (c.adults.zip (List.range c.adults.length)).map fun (a, i) => person a (if i = 0 then c.pensionContributions else 0)
  let unsup :=
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then
      ["interest, dividends, rents and gains not modelled"] else []) ++
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["self-employed contributions not modelled"] else []) ++
    (if c.pensionContributions ≠ 0 then ["approved pension contributions deducted from the first adult's wages (s. 44A; TAJ); the Fourth Schedule limit not read, none applied"] else [])
  Out.make c "JM" "JMD" (sumInts (ps.map (·.tax)))
    (surtaxes := [("educationTax", sumInts (ps.map (·.edTax)))])
    (employeeSocial := sumInts (ps.map (fun p => p.nis + p.nht)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.si))), Out.d "nis" (sumInts (ps.map (·.nis))),
      Out.d "nht" (sumInts (ps.map (·.nht))),
      Out.dStr "note" "YA 2026 effective threshold 1,876,614 (TAJ Table #3); 25 % to 6M of statutory income, 30 % above; NIS 3 % to 5M, NHT 2 %, Education Tax 2.25 % (TAJ table; Income Tax (Amendment) Act 2025 s. 4 bands)"])
    -- Income Tax (Amendment) Act 2025 s. 4, inserting ITA s. 30(1)(a)(xviii), applies to YA 2025 onward:
    -- "exceeding $1,700,088.00 but not exceeding $6,000,000.00 ... 25 cents"; "exceeding $6,000,000.00 ... 30 cents".
    -- Official https://lipj.gov.jm/cms/uploads/No_3_The_Income_Tax_Amendment_Act_2025_bdbb20a1f2.pdf
    -- Held law/lipj_income_amendment_2025_complete.pdf SHA256 5ae6e4262c0b01b4fd95efe50841a8ee7c76a696f6a06c52e854a6fe5de8e80c.
    -- TAJ Payroll Taxes and Statutory Contributions (April 2025), Table #3, gives the YA 2026 effective threshold.
    (unsupported := unsup ++ ["YA 2026 annual threshold from TAJ Payroll Table #3 (29 April 2025); 25/30% bands from Income Tax (Amendment) Act 2025 s. 4; full consolidated Act not checked",
      "age limits for NIS/NHT/Education Tax not read (applied at all ages)", "annual computation with the effective threshold (PAYE is monthly)"])

/- TAJ Illustration 2 (April 2025, 480,000 a month with a 4 % pension contribution: statutory income 448,300 a month),
on a year: 5,760,000 with 230,400: NIS 150,000 (the 5,000,000 ceiling), statutory income 12 x 448,300. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person { age := 40, wages := 5760000 } 230400).si = 12 * 448300 ∧ (person { age := 40, wages := 5760000 } 230400).edTax = 121041

-- Y2026 (builder 2): year 2026; the 1.x guards at the 2026 threshold
def country : Country := { code := "JM", name := "Jamaica (Income Tax Act; TAJ tables)", currency := "JMD", year := "2026", compute := out }

/-- The scale part of the tax: 25 % above the threshold (lower band) and 30 % above 6,000,000. -/
def sched : Schedule := Schedule.ofList [(0, 0), (threshold, 2500), (6000000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem sched_progressive : sched.progressive = true := by decide

/- TAJ Table # 2: 1,700,088 x 3/12 + 1,799,376 x 9/12 = 1,774,554. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 1799376 * 3 / 12 + 1902360 * 9 / 12 = 1876614
#guard taxOf 6000000 threshold = 1030846
#guard taxOf 1774554 threshold = 0
#guard (List.range 3).all (fun i => taxOf (2000000 + i) threshold = sched.tax Rule.unitDown (2000000 + i))


/- Income Tax (Amendment) Act 2025 s. 4 (25 % of statutory income above the threshold up to $6,000,000, 30 % above;
TAJ employer table law/jm_taj_payroll_rates_employer_dec2025.txt: "Threshold up to $6M -25% ... $6M - 30%"), YA 2026
threshold 1,876,614 (TAJ Table #3). Statutory income 7,345,681:
  0.25 x (6,000,000 - 1,876,614) = 1,030,846.5; 0.30 x 1,345,681 = 403,704.3; sum 1,434,550.8 -> 1,434,550. -/
-- provenance: statute (Income Tax (Amendment) Act 2025 s. 4; TAJ Table #3 threshold)
#guard taxOf 7345681 threshold = 1434550
/- Statutory income 7,345,685: 0.25 x 4,123,386 = 1,030,846.5; 0.30 x 1,345,685 = 403,705.5; sum 1,434,552 (exact). -/
-- provenance: statute (Income Tax (Amendment) Act 2025 s. 4; TAJ Table #3 threshold)
#guard taxOf 7345685 threshold = 1434552
/- NIS 3 % of gross emoluments not exceeding $5,000,000, NHT 2 % of gross emoluments (TAJ employer table, Dec 2025:
"exceeding $5,000,000"; TAJ Table #5 "NIS Contribution 3% ... not exceeding $5,000,000", "NHT Contribution 2%").
Wages 5,234,567: NIS 3% x 5,000,000 = 150,000; NHT 2% x 5,234,567 = 104,691.34 -> 104,691.
Wages 3,456,789: NIS 3% x 3,456,789 = 103,703.67 -> 103,703. -/
-- provenance: statute (TAJ payroll table Dec 2025, NIS and NHT employee rows)
#guard (person { age := 40, wages := 5234567 } 0).nis = 150000 ∧ (person { age := 40, wages := 5234567 } 0).nht = 104691
#guard (person { age := 40, wages := 3456789 } 0).nis = 103703
/- Age relief from 65 (Income Tax (Amendment) Act 2025 s. 3(b): "attained the age of sixty-five years"; TAJ table: age
relief 250,040). Wages 3,000,000: NIS 90,000, statutory income 2,910,000.
  age 64: 0.25 x (2,910,000 - 1,876,614) = 0.25 x 1,033,386 = 258,346.5 -> 258,346;
  age 65: 0.25 x (2,910,000 - 1,876,614 - 250,040) = 0.25 x 783,346 = 195,836.5 -> 195,836. -/
-- provenance: statute (Income Tax (Amendment) Act 2025 s. 3(b); TAJ age relief 250,040)
#guard (person { age := 64, wages := 3000000 } 0).tax = 258346 ∧ (person { age := 65, wages := 3000000 } 0).tax = 195836
end JmTax26
