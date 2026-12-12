import R4Common
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Uganda 2025: corporate income tax (1200) and withholding (generated from `R4/specs/ug.json`)

Source: Income Tax Act Cap. 338 (ULII, 23 December 2024: `world/B10-anglophone-africa/ug/law/ita_2024-12-23.txt`). VAT: URA guide pages (an archived copy captures of ura.go.ug/en/value-added-tax-vat/ 2025-09-04 and thetaxman.ura.go.ug); excise: Excise Duty Act 2014 ULII consolidation at 2023-12-31 (an archived copy 2025-05-21) and the Excise Duty (Amendment) Act 2024 (parliament.go.ug CMIS PDF); saved in `global/R4/fetch/ug8/` with SHA256SUMS.

Third Schedule Part III: "1. The income tax rate applicable to companies, other than mining companies, for the purposes of section 7 is 30%." Interest of group members is capped at thirty percent of tax EBITDA (s. 25 (3)-(4), excess carried forward three years): not applied (the company input does not say whether it belongs to a group).

Third Schedule Part IV: "1. The withholding tax rate applicable under section 81, 82, 83 or 84 excluding interest on Government securities is 15%." (s. 82: dividends, interest, royalties, natural resource payments, management charges to non-residents).
-/

namespace UgGlobal
open TaxKernel TaxKernel.Global

def citR : CorpRegime :=
  { name := "Income tax (companies)", sched := Schedule.flat 3000, lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citR_valid : TaxKernel.Global.CorpRegime.wf citR = true := by decide

def minT : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR minT { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1 == 3000299
#guard R4.corpTax citR minT { profit := 0, turnover := 1000000000, lossesForward := 0 } 1 == 0
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1 == 0
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1 == 300000
def whtR : Wht :=
  { name := "Non-resident withholding tax",
    rules := [{ kind := .dividend, rateBp := 1500, statute := "ITA Third Schedule Part IV para 1 (15 %)" },
              { kind := .interest, rateBp := 1500, statute := "ITA Third Schedule Part IV para 1 (15 %)" },
              { kind := .royalty, rateBp := 1500, statute := "ITA Third Schedule Part IV para 1 (15 %)" },
              { kind := .services, rateBp := 1500, statute := "ITA Third Schedule Part IV para 1 (15 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtR_valid : TaxKernel.Global.Wht.wf whtR = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 150000
#guard whtR.amount { kind := .interest, amount := 1000000 } == 150000
#guard whtR.amount { kind := .royalty, amount := 1000000 } == 150000
#guard whtR.amount { kind := .services, amount := 1000000 } == 150000
/- G-gft2-UG (30 Nov 2026). Income Tax Act Cap. 338 (ULII, 23 December 2024, the model's held copy) s. 4 (5):
"where the gross turnover of a resident taxpayer for a year of income derived from carrying on a business or businesses
is less than one hundred fifty million shillings, the income tax payable by the taxpayer for the year of income shall be
determined in accordance with Schedule 3 to this Act, unless the taxpayer elects by notice in writing to the Commissioner
General for subsection (2) to apply; and—(a)the tax shall be a final tax on the business income of the taxpayer";
s. 4 (8): not for "medical, dental, architectural, engineering, accounting, legal or other professional services, public
entertainment services, public utility services or construction services". Schedule 3 Part I para 1 (with records):
nil to 10 million; 0.4 % of the turnover above 10 million to 30 million; 80 000 plus 0.5 % above 30 million to 50 million
(the ULII text prints "Eight thousand", the URA Guide FY2025/26 7.1.3 "UGX 80,000", which 0.4 % of 20 million gives);
180 000 plus 0.6 % above 50 million to 80 million; 360 000 plus 0.7 % above 80 million. Applied to a resident company,
in place of the 30 % tax, unless `company.flags` holds "presumptiveOptOut" (the s. 4 (5) election) or
"professionalServices" (s. 4 (8)). The without-records amounts and the Schedule 3 para 2 credits are not applied. -/
def presumptiveSched : Schedule :=
  Schedule.ofList [(0, 0), (10000000, 40), (30000000, 50), (50000000, 60), (80000000, 70)]

-- provenance: property (well-formedness of the parameter record)
theorem presumptiveSched_valid : TaxKernel.Schedule.wf presumptiveSched = true := by decide

def presumptiveApplies (g : CanonGlobal) : Bool :=
  decide (0 < g.company.turnover) && decide (g.company.turnover < 150000000)
    && !g.company.flags.contains "presumptiveOptOut" && !g.company.flags.contains "professionalServices"
    && !(g.raw.getObjValD TaxKernel.K.«resident».name == Lean.Json.bool false)

def presumptiveCharge (g : CanonGlobal) : Charge :=
  charge .cit "Income tax (small business taxpayer, presumptive)" g.company.turnover id (fun x => presumptiveSched.tax {} x)
    (statute := "ITA Cap. 338 s. 4 (5), (8); Schedule 3 Part I para 1 (gross turnover below 150 million shillings: final tax on turnover, with records)")

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard presumptiveSched.tax {} 10000000 == 0 && presumptiveSched.tax {} 30000000 == 80000
#guard presumptiveSched.tax {} 50000000 == 180000 && presumptiveSched.tax {} 125000000 == 675000

def corporate : Family :=
  { name := "1200 Income tax (companies)", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      (if presumptiveApplies g then [presumptiveCharge g]
       else [R4.citCharge citR minT g.company "ITA Cap. 338 Third Schedule Part III para 1 (30 %)" (step := 1)])
      ++ whtR.charges g.company }

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["ITA s. 25 (3): interest of group members capped at 30 % of tax EBITDA (group membership not an input): not applied", "mining companies' formula rate not applied"]
  ++ (if presumptiveApplies g then ["s. 4 (5) presumptive tax on gross turnover (Schedule 3, with records) in place of the 30 % tax: state company.flags presumptiveOptOut for the election, professionalServices for the s. 4 (8) businesses; withholding and provisional tax credits (Schedule 3 para 2) not applied"] else [])

end UgGlobal
