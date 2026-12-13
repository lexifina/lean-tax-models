import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Sudan: personal income tax, Income Tax Act 1986 as amended, assessment year 2025 (law of the Government of Sudan)

Authority: the model is the law administered by the Taxation Chamber of the Government of the Republic of the Sudan
(tax.gov.sd), the only authority with published tax law; territory under other control during the conflict is not
distinguished. Grade B: the Act is accessible but its amounts may have been changed by later finance laws not reached.

Sources (Taxation Chamber, tax.gov.sd/laws/ "القوانين و اللوائح", uploads of February 2025, fetched from the laptop;
files in `sd/law/`):
* "The Income Tax Act, 1986" (Ministry of Justice English consolidation, Sudan Currency Printing Press;
  `Income-tax.pdf`, 140 pages).
  - s. 29(1): "Tax shall be paid, on business profits, and on estates leases income ... at the rates set forth in
    Sector (A) of Schedule III annexed hereto".
  - s. 30: "The tax, on the personal income, shall be paid at the rates set forth in Sector (B) of Schedule III
    annexed hereto".
  - Schedule III Sector (A): "Tax shall be due for payment on business profits and estates leases income at the
    following rates:— (A) in respect of resident and non-resident persons and Professionals according to the
    following table: For the first 3000 Pounds: Nill; For the next 3000 Pounds: 5%; For the next 4000 Pounds:
    10%; For more than the same: 15%" (amendment note Act No. 10, 2003 / Act No. 15, 2006 / Act No. 25, 2007 /
    Act No. 30, 2008 / Act No. 34, 2011 beneath the table).
  - Schedule III Sector (B): "Rates of Personal Income Tax (See Section 30) ... Resident and non-resident person |
    Income in Sudanese Pound | Rate | For the 9,090 pounds | Nill | For the next 120 pounds | 5% | For the next
    240 pounds | 10% | Above that | 15% | The threshhold exempted from tax shall not be enjoyed by non-resident
    individuals"; the amendment note under the table reads "Act No. 25, 2013" (symbol font).
  - s. 2: "Assessment year" means twelve months. The tables do not say whether their amounts are monthly or
    annual; the model applies them to annual personal income and annual business profits (the assessment is
    annual; employers withhold monthly, s. 41).
* The Arabic text (`income1.pdf`) and the Income Tax Regulations 2021/2022 were downloaded; their text layer is not
  searchable (no Arabic OCR on the build server): not used.
Not reached: finance laws after 2013 that may change Sector (A) or Sector (B); social insurance (National Social
Insurance Fund law); Sector A sub-paragraphs (b) estates leases income, (c)(1)–(7) company rates; Sector B
non-resident denial of threshold.

Conditions modelled (Sector A):
* Business profits of resident/non-resident persons and professionals: `adult.selfEmployment > 0` → Sector (A)(A)
  rates (progressive schedule, 0 / 5 / 10 / 15 %).
Not modelled: s. 29 allowable deductions; Sector A(b) estates leases rates; Sector A(c) company rates (handled
separately in Corporate.lean); Schedule I exemptions; Schedule II deductions; non-resident threshold denial.
-/

namespace SdTax
open TaxKernel

/-- Schedule III Sector (B): personal income tax on wages and salaries, applied annually. -/
def sched : Schedule := Schedule.ofList [(0, 0), (9090, 500), (9210, 1000), (9450, 1500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/-- Schedule III Sector (A)(A): business profits tax on individuals and professionals, applied annually.
    ITA 1986 s.29(1) and Schedule III Sector (A): 0% on first SDG 3,000; 5% on next 3,000;
    10% on next 4,000; 15% above. Amendment note: Act No. 10, 2003 / 15, 2006 / 25, 2007 / 30, 2008 / 34, 2011. -/
def schedA : Schedule := Schedule.ofList [(0, 0), (3000, 500), (6000, 1000), (10000, 1500)]

-- provenance: property (well-formedness of the parameter record)
theorem schedA_valid : TaxKernel.Schedule.wf schedA = true := by decide

def out (c : HouseholdLine) : Out :=
  let ps := c.adults.map fun a => sched.tax Rule.unitDown (pos a.wages)
  let bps := c.adults.map fun a => schedA.tax Rule.unitDown (pos a.selfEmployment)
  let unsup :=
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then
      ["estates leases income and other income not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions not modelled"] else [])
  /- Social Insurance Act 1990 art. 25(2) (Act No. 14 of 1997; Ministry of Justice Sudan Laws portal, held
  owners/SD/evidence/moj-social-insurance-1990-ar.html): «بنسبة 25% من الأجر الشهري ... بنسبة 17% على صاحب العمل و8% على
  المؤمن عليه»: the insured worker's 8 % of the wages, no ceiling (the employer's 17 % is in SdGlobal/Social.lean).
  Not deducted from the wage tax here (Schedule II not modelled). -/
  let insured := sumInts (c.adults.map fun a => pos a.wages * 8 / 100)
  Out.make c "SD" "SDG" (sumInts ps + sumInts bps) (employeeSocial := insured)
    (detail := [Out.d "personalIncome" (sumInts (c.adults.map fun a => pos a.wages)),
      Out.dStr "authority" "Government of Sudan (Taxation Chamber, tax.gov.sd)",
      Out.dStr "note" "Schedule III Sector (B) (wages, s.30, Act No.25/2013) and Sector (A)(A) (business profits, s.29(1), Act No.34/2011) as printed in the Ministry of Justice consolidation, applied annually"])
    (unsupported := unsup ++ ["Schedule I exemptions (allowances) and Schedule II deductions not modelled: gross income taxed",
      "finance laws after 2013 not reached: Sector (A) and (B) amounts may be out of date", "employee social insurance: 8 % of wages (Social Insurance Act 1990 art. 25(2)); art. 4(2) exclusions, the health-insurance share and the 2016 Act not read",
      "unit of the Sector amounts (monthly or annual) not stated in the table: annual assumed"])

def country : Country := { code := "SD", name := "Sudan (Income Tax Act 1986)", currency := "SDG", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide
theorem schedA_progressive : schedA.progressive = true := by decide

/- Hand-computed Sector B: tax on first 9,450 pounds = 6 + 24 = 30; every pound above bears 15 %. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax Rule.unitDown 9450 = 30
#guard sched.tax Rule.unitDown 19450 = 30 + 1500

/- Hand-computed Sector A: tax at 3,000 = 0; at 6,000 = 150; at 10,000 = 550; at 20,000 = 2050. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard schedA.tax Rule.unitDown 3000 = 0
#guard schedA.tax Rule.unitDown 6000 = 150
#guard schedA.tax Rule.unitDown 10000 = 550
#guard schedA.tax Rule.unitDown 20000 = 2050

-- provenance: statute (ITA 1986 Schedule III Sector (B), Act No. 25/2013: 0 % to 9,090; 5 % to 9,210; 10 % to 9,450; 15 % above.
-- Wages 123,457: 5 % x 120 = 6; 10 % x 240 = 24; 15 % x 114,007 = 17,101.05; total 17,131.05, rounded down 17,131)
#guard sched.tax Rule.unitDown 123457 = 17131
-- provenance: statute (ITA 1986 s. 29(1), Schedule III Sector (A)(A): 0 % on first 3,000; 5 % on next 3,000; 10 % on next 4,000; 15 % above.
-- Profits 123,457: 150 + 400 + 15 % x 113,457 = 17,018.55; total 17,568.55, rounded down 17,568)
#guard schedA.tax Rule.unitDown 123457 = 17568
-- provenance: statute (Social Insurance Act 1990 art. 25(2): insured 8 % of the wage; 8 % x 123,457 = 9,876.56, rounded down 9,876;
-- Sector (B) tax on the same wages 17,131 as above)
#guard (out { id := "t", adults := [{ wages := 123457 }] }).employeeSocial = 9876
#guard (out { id := "t", adults := [{ wages := 123457 }] }).incomeTax = 17131
-- provenance: statute (Sector (A)(A) on self-employment 123,457 = 17,568 as above; no insured share on business profits)
#guard (out { id := "t", adults := [{ selfEmployment := 123457 }] }).incomeTax = 17568

end SdTax
