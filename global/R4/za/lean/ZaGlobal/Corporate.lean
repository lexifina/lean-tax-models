import R4Common

/-!
# South Africa 2025: corporate income tax (1200) and withholding (generated from `R4/specs/za.json`)

Sources: SARS web pages saved locally; the acts held by Global law are not reached (GL). Amending acts fetched from sars.gov.za (redirects to wp-content/uploads/Legal/AmendActs/*.pdf),and layout text.

Act 3 of 2026, Schedule I para 3: "The rate of tax referred to in section 2(1) to be levied in respect of the taxable income of a company (other than a public benefit organization, recreational club or small business funding entity referred to in paragraph 4 or a small business corporation referred to in paragraph 5), in respect of any year of assessment ending on or after 1 April 2025 is, subject to the provisions of paragraph 12, as follows: (a) 27 per cent of the taxable income of any company". Act 19 of 2023 para 3 (a) prints the same 27 % for years ending on or after 1 April 2023.

SARS dividends-tax page (budget update of 25 February 2026: no change; facts, paraphrased): 20 % dividends tax, withheld by the company paying the dividend. Withholding tax on interest and royalties (15 %) not read. (kernel 2.3.0 incomplete withholding): interest 15 %: Income Tax Act 1962 s. 50A-50H (withholding tax on interest 15 %, final; SARS page fetched 2026-11-21, official secondary); royalty 15 %: Income Tax Act 1962 s. 49A-49H (withholding tax on royalties 15 %, final; SARS page fetched 2026-11-21, official secondary) Service fees to non-resident companies, both 2025 and 2026: 0 general withholding after repeal. Act 15 of 2016 s. 60: "Part IVC of Chapter II of the Income Tax Act, 1962, is hereby repealed"; "comes into operation on 1 January 2017". Original Gazette 40562 (19 January 2017), https://www.gov.za/sites/default/files/gcis_document/201701/a15of2016taxationlawsamendact.pdf ; SHA256 1a11fb5dc37f05817d465875e8f93b28c2d5b8b6c8e51e6ba6fc3ecc4c207bbe; held evidence and conditions: Special payment categories and normal-tax assessment are outside this rule.
-/

namespace ZaGlobal
open TaxKernel TaxKernel.Global

def citR : CorpRegime :=
  { name := "Corporate income tax", sched := Schedule.flat 2700, lossFull := -1, lossExcessBp := 10000 }

def minT : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
#guard R4.corpTax citR minT { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1 == 2700269
#guard R4.corpTax citR minT { profit := 0, turnover := 1000000000, lossesForward := 0 } 1 == 0
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1 == 0
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1 == 270000
def whtR : Wht :=
  { name := "Dividends tax",
    rules := [{ kind := .dividend, rateBp := 2000, statute := "ITA 1962 s. 64E (20 %; SARS, official secondary)" },
              { kind := .interest, rateBp := 1500, statute := "Income Tax Act 1962 s. 50A-50H (withholding tax on interest 15 %, final; SARS page fetched 2026-11-21, official secondary)" },
              { kind := .royalty, rateBp := 1500, statute := "Income Tax Act 1962 s. 49A-49H (withholding tax on royalties 15 %, final; SARS page fetched 2026-11-21, official secondary)" },
              { kind := .services, rateBp := 0, toCompany := some true, statute := "Taxation Laws Amendment Act 15 of 2016 s. 60: Part IVC of Chapter II is hereby repealed; effective 1 January 2017. No general service-fee withholding for ordinary payments to non-resident companies (2025 and 2026); normal income tax remains separate." }] }
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 200000
#guard whtR.amount { kind := .interest, amount := 1000000 } == 150000
#guard whtR.amount { kind := .royalty, amount := 1000000 } == 150000
#guard whtR.amount { kind := .services, amount := 1000000, toCompany := true } == 0
def corporate : Family :=
  { name := "1200 Corporate income tax", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else [R4.citCharge citR minT g.company "Income Tax Act 1962 s. 5 (2); Rates and Monetary Amounts and Amendment of Revenue Laws Act 3 of 2026 Schedule I para 3 (a) (27 %, years of assessment ending on or after 1 April 2025); Act 19 of 2023 Schedule para 3 (a) (27 %, years ending on or after 1 April 2023)" (step := 1)] ++ whtR.charges g.company }

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["small business corporations (para 5, 0-27 % bands), gold mining formula and long-term insurers' funds (para 3 (b)-(d)) not modelled; assessed losses are carried forward under s. 20 (80 % limit above R1 million from 2023, not modelled)", "South Africa: dividends, interest and royalty withholding continue under their own rules. Ordinary service fees to non-resident companies: no general withholding following Act 15 of 2016 s. 60; normal-tax assessment and special payment categories are separate."]

end ZaGlobal
