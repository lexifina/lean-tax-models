import ZaGlobal.ChargeIds
import R4Common
import TaxKernel.WellFormed

/-!
# South Africa 2025: corporate income tax (1200) and withholding (generated from `R4/specs/za.json`)

Sources: SARS web pages saved locally (`world/B02-g20/za/law/sars_intdiv.html`); the acts held by Global law are not reached (GL) in this pass. Amending acts fetched from sars.gov.za (redirects to wp-content/uploads/Legal/AmendActs/*.pdf), saved in `global/R4/fetch/za8/` with SHA256SUMS and layout text.

Act 3 of 2026, Schedule I para 3: "The rate of tax referred to in section 2(1) to be levied in respect of the taxable income of a company (other than a public benefit organization, recreational club or small business funding entity referred to in paragraph 4 or a small business corporation referred to in paragraph 5), in respect of any year of assessment ending on or after 1 April 2025 is, subject to the provisions of paragraph 12, as follows: (a) 27 per cent of the taxable income of any company". Act 19 of 2023 para 3 (a) prints the same 27 % for years ending on or after 1 April 2023.

SARS dividends-tax page (budget update of 25 February 2026: no change; facts, paraphrased): 20 % dividends tax, withheld by the company paying the dividend. Withholding tax on interest and royalties (15 %) not read. Twelfth pass (kernel 2.3.0 grade-C withholding): interest 15 %: Income Tax Act 1962 s. 50A-50H (withholding tax on interest 15 %, final; SARS page fetched 2026-11-21, R4/fetch/za12, official secondary); royalty 15 %: Income Tax Act 1962 s. 49A-49H (withholding tax on royalties 15 %, final; SARS page fetched 2026-11-21, R4/fetch/za12, official secondary) Service fees to non-resident companies, both 2025 and 2026: 0 general withholding after repeal. Act 15 of 2016 s. 60: "Part IVC of Chapter II of the Income Tax Act, 1962, is hereby repealed"; "comes into operation on 1 January 2017". Original Gazette 40562 (19 January 2017), https://www.gov.za/sites/default/files/gcis_document/201701/a15of2016taxationlawsamendact.pdf ; SHA256 1a11fb5dc37f05817d465875e8f93b28c2d5b8b6c8e51e6ba6fc3ecc4c207bbe; held evidence and conditions: global/owners/ZA/LAW.md. Special payment categories and normal-tax assessment are outside this rule.
-/

namespace ZaGlobal
open TaxKernel TaxKernel.Global

def citR : CorpRegime :=
  { name := "Corporate income tax", sched := Schedule.flat 2700, lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citR_valid : TaxKernel.Global.CorpRegime.wf citR = true := by decide

def minT : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR minT { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1 == 2700269
#guard R4.corpTax citR minT { profit := 0, turnover := 1000000000, lossesForward := 0 } 1 == 0
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1 == 0
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1 == 270000
def whtR : Wht :=
  { name := "Dividends tax",
    rules := [{ kind := .dividend, rateBp := 2000, statute := "ITA 1962 s. 64E (20 %; SARS, official secondary)", chargeId := some ZaGlobal.ChargeIds.DwtDividend },
              { kind := .interest, rateBp := 1500, statute := "Income Tax Act 1962 s. 50A-50H (withholding tax on interest 15 %, final; SARS page fetched 2026-11-21, R4/fetch/za12, official secondary)", chargeId := some ZaGlobal.ChargeIds.DwtInterest },
              { kind := .royalty, rateBp := 1500, statute := "Income Tax Act 1962 s. 49A-49H (withholding tax on royalties 15 %, final; SARS page fetched 2026-11-21, R4/fetch/za12, official secondary)", chargeId := some ZaGlobal.ChargeIds.DwtRoyalty },
              { kind := .services, rateBp := 0, toCompany := some true, statute := "Taxation Laws Amendment Act 15 of 2016 s. 60: Part IVC of Chapter II is hereby repealed; effective 1 January 2017. No general service-fee withholding for ordinary payments to non-resident companies (2025 and 2026); normal income tax remains separate.", chargeId := some ZaGlobal.ChargeIds.DwtServicesZero }] }
-- L057 D18: every rule names its typed id (read by the `Periods.headings` family selector)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR.rules.all (·.chargeId.isSome)

-- provenance: property (well-formedness of the parameter record)
theorem whtR_valid : TaxKernel.Global.Wht.wf whtR = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 200000
#guard whtR.amount { kind := .interest, amount := 1000000 } == 150000
#guard whtR.amount { kind := .royalty, amount := 1000000 } == 150000
#guard whtR.amount { kind := .services, amount := 1000000, toCompany := true } == 0
/- G-gft2-ZA (30 Nov 2026). Small business corporations and micro businesses.
Rates and Monetary Amounts and Amendment of Revenue Laws Act 3 of 2026 (Gazette 54446, 1 April 2026; held
`R4/fetch/za8/act-3-of-2026.txt`) Schedule I para 5: "The rate of tax referred to in section 2(1) to be levied in respect
of the taxable income of any company, which qualifies as a small business corporation as defined in section 12E of the
Income Tax Act, 1962, in respect of any year of assessment ending on or after 1 April 2025, subject to paragraph 10, is
set out in the table below: Not exceeding R95 750 0 per cent of taxable income; Exceeding R95 750 but not exceeding
R365 000 7 per cent of amount by which taxable income exceeds R95 750; Exceeding R365 000 but not exceeding R550 000
R18 848 plus 21 per cent of amount by which taxable income exceeds R365 000; Exceeding R550 000 R57 698 plus 27 per cent
of amount by which taxable income exceeds R550 000". Act 19 of 2023 para 5 prints the same table for years ending on or
after 1 April 2023.
Income Tax Act 1962 s. 12E (4) (a) (i) (as substituted by Act 23 of 2013 s. 7 (1), from 1 April 2013; the consolidated
s. 12E is not held: read from a consolidated copy): a small business corporation is one whose "gross income for the
year of assessment does not exceed an amount equal to R20 million". Turnover is read as that gross income.
Conditions (ii)-(iv) (shareholders natural persons holding no other shares, investment and personal-service income at
most 20 %, not a personal service provider) are facts the input does not carry: the rates apply only when
`company.flags` holds "smallBusinessCorporation" (those conditions attested), and then only while the turnover is not
above R20 million. The table's rounded R18 848 is 50 cents above 7 % of R269 250, so above R365 000 the
bands below give 50 cents less than the table.
Act 3 of 2026 para 8: "The rate of tax referred to in section 2(2) to be levied in respect of the taxable turnover of a
person that is a registered micro business as defined in paragraph 1 of the Sixth Schedule ... in respect of any year
of assessment commencing on or after 1 March 2025": 0 % to R335 000; 1 % above R335 000 to R500 000; R1 650 plus 2 %
above R500 000 to R750 000; R6 650 plus 3 % above R750 000. Registration is an election (Sixth Schedule para 4), for a
qualifying turnover not above R1 million (para 2, not held): applied only when `company.flags` holds
"smallBusinessElected" and the turnover is within R1 million, in place of the income tax on taxable income. -/

def sbcSched : Schedule := Schedule.ofList [(0, 0), (95750, 700), (365000, 2100), (550000, 2700)]

-- provenance: property (well-formedness of the parameter record)
theorem sbcSched_valid : TaxKernel.Schedule.wf sbcSched = true := by decide

/-- s. 12E (4) (a): conditions (ii)-(iv) attested by the flag; (i) gross income (turnover) not above R20 million. -/
def isSbc (g : CanonGlobal) : Bool :=
  decide (2023 ≤ g.year) && g.company.flags.contains "smallBusinessCorporation"
    && decide (g.company.turnover ≤ 20000000)

/-- LAW FIX (A8, 11 Dec 2026): years of assessment ending between 1 April 2026 and 31 March 2027 (the 2026 key, as the
2027 tax year table of individuals): SARS "Companies, Trusts and Small Business Corporations (SBC)" (sars.gov.za, Budget
25 February 2026, page read 11 Dec 2026, law/sars_rates_companies_20261211): "Not exceeding 99 000 | 0% of taxable income
| 99 001– 365 000 | 7% of taxable income above 99 000 | 365 001 – 550 000 | 18 620 + 21% ... | 550 001 and above | 57 470
+ 27%". The 2025 key keeps `sbcSched` (95 750). -/
def sbcSched26 : Schedule := Schedule.ofList [(0, 0), (99000, 700), (365000, 2100), (550000, 2700)]

-- provenance: property (well-formedness of the parameter record)
theorem sbcSched26_valid : TaxKernel.Schedule.wf sbcSched26 = true := by decide

def citFor (g : CanonGlobal) : CorpRegime :=
  let sbc : Schedule := if decide (2026 ≤ g.year) then sbcSched26 else sbcSched
  if isSbc g then { citR with name := "Corporate income tax (small business corporation)", sched := sbc } else citR

def turnoverTaxSched : Schedule := Schedule.ofList [(0, 0), (335000, 100), (500000, 200), (750000, 300)]

-- provenance: property (well-formedness of the parameter record)
theorem turnoverTaxSched_valid : TaxKernel.Schedule.wf turnoverTaxSched = true := by decide

/-- Sixth Schedule: a registered micro business (elected), turnover not above R1 million. -/
def microElected (g : CanonGlobal) : Bool :=
  decide (2025 ≤ g.year) && g.company.flags.contains "smallBusinessElected"
    && decide (0 < g.company.turnover) && decide (g.company.turnover ≤ 1000000)

/-- LAW FIX (A8, 11 Dec 2026): 2027 tax year (1 March 2026 - 28 February 2027, the 2026 key): SARS "Turnover Tax"
(sars.gov.za, page read 11 Dec 2026, law/sars_rates_turnover_tax_20261211): "1 – 600 000 | 0% ... 600 001 – 950 000 | 1%
... 950 001 – 1400 000 | 3 500 + 2% ... 1401 001 and above | 12 500 + 3%". The 2025 key keeps `turnoverTaxSched`. -/
def turnoverTaxSched26 : Schedule := Schedule.ofList [(0, 0), (600000, 100), (950000, 200), (1400000, 300)]

-- provenance: property (well-formedness of the parameter record)
theorem turnoverTaxSched26_valid : TaxKernel.Schedule.wf turnoverTaxSched26 = true := by decide

def turnoverTaxCharge (g : CanonGlobal) : Charge :=
  charge .cit "Turnover tax (registered micro business)" g.company.turnover id
    (fun x => (if decide (2026 ≤ g.year) then turnoverTaxSched26 else turnoverTaxSched).tax {} x)
    (statute := if decide (2026 ≤ g.year) then "Income Tax Act 1962 s. 2 (2), Sixth Schedule; 2027 tax year (SARS Turnover Tax, Budget 2026): 0 % to R600 000, 1 %, R3 500 plus 2 %, R12 500 plus 3 % above R1 400 000"
      else "Income Tax Act 1962 s. 2 (2), Sixth Schedule; Act 3 of 2026 Schedule I para 8 (0 % to R335 000, 1 %, R1 650 plus 2 %, R6 650 plus 3 % above R750 000)")

def citStatuteFor (g : CanonGlobal) : String :=
  if isSbc g then "Income Tax Act 1962 s. 12E (4) (a) (gross income not above R20 million); Act 3 of 2026 Schedule I para 5 (years ending on or after 1 April 2025); Act 19 of 2023 para 5 (small business corporation: 0 %, 7 %, 21 %, 27 %)"
  else "Income Tax Act 1962 s. 5 (2); Rates and Monetary Amounts and Amendment of Revenue Laws Act 3 of 2026 Schedule I para 3 (a) (27 %, years of assessment ending on or after 1 April 2025); Act 19 of 2023 Schedule para 3 (a) (27 %, years ending on or after 1 April 2023)"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ({ citR with sched := sbcSched } : CorpRegime).citTax { profit := 95750 } == 0
#guard ({ citR with sched := sbcSched } : CorpRegime).citTax { profit := 105750 } == 700
#guard turnoverTaxSched.tax {} 500000 == 1650 && turnoverTaxSched.tax {} 750000 == 6650 && turnoverTaxSched.tax {} 1000000 == 14150

def corporate : Family :=
  { name := "1200 Corporate income tax", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      (if microElected g then [turnoverTaxCharge g] else [R4.citCharge (citFor g) minT g.company (citStatuteFor g) (step := 1)])
      ++ whtR.charges g.company }

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["gold mining formula and long-term insurers' funds (para 3 (b)-(d)) not modelled; assessed losses are carried forward under s. 20 (80 % limit above R1 million from 2023, not modelled)", "South Africa: dividends, interest and royalty withholding continue under their own rules. Ordinary service fees to non-resident companies: no general withholding following Act 15 of 2016 s. 60; normal-tax assessment and special payment categories are separate."]
  ++ (if isSbc g then ["small business corporation (s. 12E, Act 3 of 2026 para 5): turnover taken as gross income; the shareholder, other-shares, 20 % investment and personal-service and personal-service-provider conditions attested by the flag smallBusinessCorporation"] else [])
  ++ (if !isSbc g && decide (2023 ≤ g.year) && decide (0 < g.company.turnover) && decide (g.company.turnover ≤ 20000000) then ["turnover within the R20 million of s. 12E (4) (a) (i): the small business corporation rates (Act 3 of 2026 para 5) apply if conditions (ii)-(iv) are met; state them with company.flags smallBusinessCorporation (not applied)"] else [])
  ++ (if microElected g then ["turnover tax (Sixth Schedule, elected): turnover taken as taxable turnover; replaces the income tax on taxable income; the exclusions of para 3 not distinguished"] else [])

end ZaGlobal

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3, applied by B4; not the model's output)
-- provenance: statute (law/sars_rates_companies_20261211.txt: "dget webpage. Companies 25 February 2026 – No changes: | Years of assessment ending on any date from… | Rate of Tax | 1 April 2026 to 31 March 2027 | 27% | 1 April 2025 to 31 March 2026 | 27", quoted): 27 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 270,000 / 2,700,000
#guard ZaGlobal.citR.citTax { profit := 1000000, turnover := 0 } == 270000
#guard ZaGlobal.citR.citTax { profit := 10000000, turnover := 0 } == 2700000
-- B3 statute tests: end
