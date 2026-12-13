import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Yemen: Income Tax Law No. 17 of 2010 (payroll tax and resident natural persons), 2025

Authority modelled: the Tax Authority whose site is `tax.gov.ye` (seat Sana'a; it publishes Law No. 8 of 2020 issued
"بالعاصمة صنعاء" by the Supreme Political Council). The internationally recognised government (Aden) applies Law
17/2010 too; no amendment of arts. 62 or 67 by either authority was found (the Sana'a site lists Law 8/2020 as the
only amending law of the income tax law). Text read: the authority's English translation of Law 17/2010
(`tax.gov.ye/images/portfolio/tax/files/incometax/17-en.pdf`, sha256 f15a682277cc…); the Arabic original was not found
on the site (access B).
* Art. 62: resident natural persons, on the annual proceeds subject to the commercial and industrial profits tax, the
  non-commercial professions tax and the salary and wages tax: "120,000 Riyal  The annual exemption limit / The next
  120,000 Riyal 10% / The next 600,000 15% / Any amount in excess of YR 840,000 20%".
* Art. 67: payroll tax "determined monthly on the total net monthly income … at a rate of 1/12 of the rates described
  in Article (62)" (read as the bands divided by 12).
* Art. 49 (a): pension premiums excluded from taxable pay (rate not read: not modelled); art. 50 (d): "Pension and
  Severance allowances" exempt.
* Art. 66: other payments (bonuses, overtime, commissions) 15 % flat: not in the household (all pay is salary).
* Law 8/2020 (Sana'a) art. 1, new art. 160 (ج) ثانياً: pay of employees of small and micro enterprises exempt: not
  modelled (employer size is not in the household; flagged).
Unit: individual; each category of income taxed on its own (schedular).
-/

namespace YeTax
open TaxKernel

/-- Art. 62 (annual bands, bp). -/
def sched : Schedule := Schedule.ofList [(0, 0), (120000, 1000), (240000, 1500), (840000, 2000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/-- Art. 67: the monthly payroll bands (art. 62 / 12). -/
def monthly : Schedule := Schedule.ofList [(0, 0), (10000, 1000), (20000, 1500), (70000, 2000)]

-- provenance: property (well-formedness of the parameter record)
theorem monthly_valid : TaxKernel.Schedule.wf monthly = true := by decide

def payrollTax (annual : Int) : Int := perPeriod 12 (fun m => monthly.tax Rule.unitDown (pos m)) (pos annual)

def profitsTax (p : Int) : Int := sched.tax Rule.unitDown (pos p)

def out (c : HouseholdLine) : Out :=
  let pay := sumInts (c.adults.map fun a => payrollTax a.wages)
  let prof := sumInts (c.adults.map fun a => profitsTax a.selfEmployment)
  Out.make c "YE" "YER" (pay + prof)
    (detail := [Out.d "payrollTax" pay, Out.d "profitsTax" prof, Out.d "taxableIncome" (sumInts (c.adults.map (·.earnings)))])
    (unsupported := ["employee pension contributions (art. 49 (a)) not modelled and not excluded",
      "Law 8/2020 (Sana'a) exemption of employees of small/micro enterprises not modelled",
      "real-estate revenue tax, interest and dividends not modelled; pensions exempt (art. 50 (d))"])

def country : Country :=
  { code := "YE", name := "Yemen (Income Tax Law 17/2010)", currency := "YER", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Art. 62's bands: 240,000 → 12,000; 840,000 → 102,000; 1,000,000 → 134,000. Art. 67: twelve months at 1/12 give
   the annual figure for even pay. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard profitsTax 240000 = 12000 ∧ profitsTax 840000 = 102000 ∧ profitsTax 1000000 = 134000
#guard payrollTax 840000 = 102000 ∧ payrollTax 1200000 = profitsTax 1200000

/- Art. 67 (ITL 17/2010, law/itl17_en.txt sha256 28a1a9b1..., in force 2026): "The tax is determined monthly on the
   total net monthly income of payroll taxpayer at a rate of 1/12 of the rates described in Article (62)"; art. 62:
   120,000 exempt, next 120,000 at 10 %, next 600,000 at 15 %, above 840,000 at 20 %. Monthly bands: 10,000 / 20,000 /
   70,000. Annual wages 1,234,567 = 12 months: 1,234,567 / 12 = 102,880 rest 7, so 7 months of 102,881 and 5 of 102,880.
   Month of 102,881: (20,000 - 10,000) x 10 % = 1,000; (70,000 - 20,000) x 15 % = 7,500; (102,881 - 70,000) x 20 %
   = 6,576.2; total 15,076.2, rounded down 15,076. Month of 102,880: 1,000 + 7,500 + 6,576 = 15,076.
   Year: 12 x 15,076 = 180,912. (A 10,001 first edge gives 180,907; a 10.01 % first rate gives 180,924.) -/
-- provenance: statute (ITL 17/2010 arts. 62 and 67; expected value by hand above)
#guard payrollTax 1234567 = 180912

end YeTax
