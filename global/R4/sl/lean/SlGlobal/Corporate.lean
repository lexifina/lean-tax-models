import R4Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Sierra Leone 2025: corporate income tax (1200) and withholding (generated from `R4/specs/sl.json`)

Sources: Income Tax Act 2000 as amended to the Finance Act 2017 (`world/B10-anglophone-africa/sl/law/Income_Tax_Act_2000_as_amended_to_Finance_Act_2017_1_83760e046c.txt`). Finance Acts 2020 (OCR), 2023, 2024 and 2025 (`world/B10-anglophone-africa/sl/law/`). GST Act 2009 compilation to 2016 (nra.gov.sl/tax-laws, `global/R4/fetch/sl8/`, SHA256SUMS); Finance Acts 2017-2025 checked for s. 14.

ITA 2000 s. 5 (1): "the chargeable income of a resident company shall be taxed at the rate or rates" of the First Schedule Part III; Part III (to FA 2017): "Rates of Tax 30%". Finance Act 2020 (OCR): "(b) In part III by deleting the figure 30 and substituting it with the following new figure (25%)". Finance Act 2023 s. 6 and Finance Act 2024 s. 11 insert minimum alternate tax lines "immediately after the line relating to the 25% rate of tax for companies"; Finance Act 2026 s. 13 (a): "Part III by repealing the 25% relating to the rate of tax applicable to resident companies ... and replacing it with 30%" (2026 onwards). FA 2025 does not amend Part III.

Finance Act 2024 s. 12 (b): "Part II by repealing and replacing that part with the following new Part II - PART II (Sections 116,117,118,119,120,121,122 and 123) Rates of tax to be withheld from payments made to non-residents: ... Dividends (section 118) 15% Interest (section 119) 15% Management/professional fees 15% Rents and royalties (section 120) 15%".
-/

namespace SlGlobal
open TaxKernel TaxKernel.Global

def citR : CorpRegime :=
  { name := "Corporate income tax", sched := Schedule.flat 2500, lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citR_valid : TaxKernel.Global.CorpRegime.wf citR = true := by decide

def minT : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR minT { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1 == 2500249
#guard R4.corpTax citR minT { profit := 0, turnover := 1000000000, lossesForward := 0 } 1 == 0
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1 == 0
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1 == 250000
def whtR : Wht :=
  { name := "Withholding on payments to non-residents",
    rules := [{ kind := .dividend, rateBp := 1500, statute := "ITA 2000 Second Schedule Part II (FA 2024): dividends 15 %" },
              { kind := .interest, rateBp := 1500, statute := "ITA 2000 Second Schedule Part II (FA 2024): interest 15 %" },
              { kind := .services, rateBp := 1500, statute := "ITA 2000 Second Schedule Part II (FA 2024): management/professional fees 15 %" },
              { kind := .royalty, rateBp := 1500, statute := "ITA 2000 Second Schedule Part II (FA 2024): rents and royalties 15 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtR_valid : TaxKernel.Global.Wht.wf whtR = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 150000
#guard whtR.amount { kind := .interest, amount := 1000000 } == 150000
#guard whtR.amount { kind := .services, amount := 1000000 } == 150000
#guard whtR.amount { kind := .royalty, amount := 1000000 } == 150000

/-- ITA s. 35 (1) (b) as replaced by the Finance Act 2021 s. 12: "30 percent of the person's income from the business". -/
def financialCostPct : Int := 30

def financialCostAddBack? (g : CanonGlobal) : Option Int := Id.run do
  let company := g.company
  let fields := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
  let costs := pos (TaxKernel.K.«financialCosts».int fields company.interestExpense)
  let gains := pos (TaxKernel.K.«taxableFinancialGains».int fields (TaxKernel.K.«interestIncome».int fields))
  if TaxKernel.K.«interestCarriedForward».int fields > 0 then return none
  if costs == 0 then return some 0
  let sector := (TaxKernel.K.«sector».str fields).toLower
  let separate := ["bank", "banking", "mining", "petroleum", "mineraloperation", "petroleumoperation"]
  if separate.contains sector || company.flags.any (fun flag => separate.contains flag.toLower) ||
      TaxKernel.K.«financialEnterprise».bool fields || TaxKernel.K.«petroleumTaxCompany».bool fields then return none
  let ordinary := company.profit + company.addBacks - company.exemptIncome + costs - gains
  let adjusted? := (fields.getObjVal? TaxKernel.K.«section35AdjustedBusinessIncome».name).toOption.bind (fun value => value.getInt?.toOption)
  let simple := g.disposals.isEmpty && g.incomes.isEmpty && company.dividendsReceived == 0 &&
    ((fields.getObjVal? TaxKernel.K.«ebitda».name).isOk == false || company.ebitda == ordinary)
  if adjusted?.isNone && !simple then return none
  -- ITA s.35(1)-(3), Finance Act 2021 s.12: financial gains plus “30 percent of the person's income from the business”.
  let limit := pos (gains + divR .down (financialCostPct * adjusted?.getD ordinary) 100)
  return some (pos (costs - limit))

-- provenance: statute (ITA s. 35 (1)-(2) as replaced by FA 2021 s. 12: profit 1,000,003 after interest 777,777 ->
-- business income before financial costs 1,777,780; limit 30 % = 533,334; disallowed 777,777 - 533,334 = 244,443)
#guard financialCostAddBack? { id := "c", entity := .company, household := { id := "c" }, company := { profit := 1000003, interestExpense := 777777 } } == some 244443

def companyForCIT (g : CanonGlobal) : Company :=
  { g.company with addBacks := g.company.addBacks + (financialCostAddBack? g).getD 0 }

def financialCostNotes (g : CanonGlobal) : List String :=
  if (financialCostAddBack? g).isNone then
    ["ITA s.35: financial-cost adjustment not modelled for a special regime, a brought-forward balance, or a mixed business base without section35AdjustedBusinessIncome"]
  else if (financialCostAddBack? g).getD 0 > 0 then
    ["ITA s.35(4): denied financial costs carry forward oldest first for up to five years; future-year balances not modelled"]
  else []

def corporate : Family :=
  { name := "1200 Corporate income tax", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else [R4.citCharge citR minT (companyForCIT g) "Income Tax Act 2000 ss. 5(1), 35 (Finance Act 2021 s.12) and First Schedule Part III as amended by the Finance Act 2020 (30 % replaced by 25 %); not amended by the Finance Acts 2021-2025 (FA 2026 restores 30 % from 2026)" (step := 1)] ++ whtR.charges g.company }

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  financialCostNotes g ++
  ["ITA s. 7A as replaced by the Finance Act 2024 s. 8: a company with an allowable loss for the year pays a minimum alternate tax of 3 % of turnover for a resident company (First Schedule Part III, FA 2023 s. 6; the 2 % of FA 2024 s. 11 is the non-resident rate; errata reviewer R17, SL 2025-FIX-B17), creditable over ten years: not modelled (the region's minimum-tax part would also apply it to profitable companies)", "the earlier rates (dividends 10 %, royalties 25 %) of the 2017 consolidation were replaced by the Finance Act 2024"]

end SlGlobal
