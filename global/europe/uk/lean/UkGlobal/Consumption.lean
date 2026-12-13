import UkGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import UkGlobal.FamilyIds

/-!
# United Kingdom 2025: VAT (5111), tobacco products duty and alcohol duty (5121)

Sources: legislation.gov.uk point-in-time versions at 2025-07-01 (`uk/law/*_2025-07-01.html`, sha256 in
`law/SHA256SUMS`): VATA 1994 s. 2, Sch. 1, 7A, 8, 9; Tobacco Products Duty Act 1979 Sch. 1; Finance (No. 2) Act 2023
s. 48 and Sch. 7 (as substituted from 1.2.2025 by Finance Act 2025 s. 63); Hydrocarbon Oil Duties Act 1979 s. 6.
* **VATA s. 2 (1)**: "VAT shall be charged at the rate of 20 per cent"; **Sch. 7A** reduced rate (5 %), Group 1
  "Supplies of domestic fuel or power"; **Sch. 8** zero rate: Group 1 Food, Group 2 Sewerage services and water, Group
  3 Books, Group 8 Transport, Group 12 Drugs, medicines; **Sch. 9** exempt: Group 1 Land, Group 2 Insurance, Group 5
  Finance, Group 6 Education, Group 7 Health and welfare. **Sch. 1 para 1 (1) (a)**: registration when taxable supplies
  in the last year "exceeded £90,000".
* **TPDA 1979 Sch. 1** cigarettes: "An amount equal to the higher of— (a) 16.5% of the retail price plus £334.58 per
  thousand cigarettes, or (b) £446.67 per thousand cigarettes".
* **F(No.2)A 2023 Sch. 7** (from 1.2.2025), per litre of alcohol: less than 3.5 % £9.61; 3.5 %-8.5 %: beer £21.78,
  spirits, wine and other fermented products £25.67; 8.5 %-22 % £29.54; exceeding 22 % £32.79.
* **HODA 1979 s. 6 (1A)**: the text in the record reads £0.5795 a litre for unleaded petrol and heavy oil; the
  temporary 5p reduction applied since March 2022 was not found in the dated record, so fuel duty is not modelled.
-/

namespace UkGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { deMinimisShareBp := 5000,  -- VAT Regulations 1995 reg. 106 (1) (ii): "does not exceed one half of all his input tax" (OWN1, 2026-11-29)
    deMinimis := 7500,  -- VAT Regulations 1995 reg. 106 (1): relevant input tax "(i) does not amount to more than £625 per month on average, and (ii) does not exceed one half of all his input tax for the period concerned, all such input tax in that period shall be treated as attributable to taxable supplies" (12 x 625 pounds a year) (OWN1, 2026-11-29)
    name := "Value added tax", standard := 2000, reduced := 500, threshold := 90000,
    classOf := fun gd => match gd with
      | .electricity | .gas => .reduced
      | .food | .water | .books | .newspapers | .transport | .medicines => .zero
      | .rent | .insurance | .financial | .education | .health => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "VATA 1994 s. 2 (1) 20 %; Sch. 7A Group 1 (5 %); Sch. 8 Groups 1, 2, 3, 8, 12 (zero); Sch. 9 Groups 1, 2, 5, 6, 7 (exempt); Sch. 1 para 1 (£90,000)"

/-- VATRegulations1995,PartVIIA55B/D/G/H/JB/K/KA, point-in-time2025.
https://www.legislation.gov.uk/uksi/1995/2518/part/VIIA/2025-07-01/data.xht
Established effective authorisation and eligibility throughout one accounting period
are caller facts. Relevant turnover is statutory VAT-inclusive turnover already determined
under the applicable basic/cash/retail method, distinct from company turnover or net supplies.
Limited-cost status and newly-registered reduction must each be explicitly determined
under55A(4)/55JB. Admission/withdrawal and mid-period status changes are not inferred.
No ordinary input credit; capital/exceptional input claims and adjustments remain unpriced.
The four categories below are unchanged by the temporary hospitality amendments. -/
def flatActive (g : CanonGlobal) : Bool :=
  TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name) == "flatRate"

def flatFact (g : CanonGlobal) (key : String) : Int :=
  intField (g.raw.getObjValD TaxKernel.K.«company».name) key (-1)

def flatCategoryBp (g : CanonGlobal) : Option Int :=
  match TaxKernel.K.«vatFlatRateCategory».str (g.raw.getObjValD TaxKernel.K.«company».name) with
  | "photography" => some 1100
  | "itConsultancy" | "accountancy" => some 1450
  | "transport" => some 1000
  | _ => none

def flatReady (g : CanonGlobal) : Bool :=
  let raw := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2025 && flatFact g "vatFlatRateTurnover" >= 0 && (flatCategoryBp g).isSome
  && (raw.getObjValAs? Bool "vatLimitedCost").isOk
  && (raw.getObjValAs? Bool "vatNewlyRegistered").isOk
  && g.company.inputs.isEmpty
  && g.company.sales.all (fun s => s.good == .other && !s.exported && decide (s.net >= 0))

def flatBp (g : CanonGlobal) : Int :=
  let raw := g.raw.getObjValD TaxKernel.K.«company».name
  (if TaxKernel.K.«vatLimitedCost».bool raw false then 1650 else (flatCategoryBp g).getD 0)
  - (if TaxKernel.K.«vatNewlyRegistered».bool raw false then 100 else 0)

def businessCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !flatActive g then [vat.businessCharge g.company vatStatute] else
  if !flatReady g then [] else
  [charge .vat "Value added tax (period accounting)" (flatFact g "vatFlatRateTurnover") id
    (fun base => divR .down (base * flatBp g) BP) (eventTag := some .supplies) (bearer := .consumer)
    (statute := "VATRegulations1995regs55B/D/G/H/JB/K/KA: authorised period accounting, VAT-inclusive relevantturnover, category or limited-cost rate, validnew-registration reduction; no input claim; https://www.legislation.gov.uk/uksi/1995/2518/part/VIIA/2025-07-01/data.xht")]

def excise : Excise :=
  { rates := [
      { good := .cigarettes, name := "Tobacco products duty (cigarettes)", perUnitNum := 33458, perUnitDen := 100000, adValoremBp := 1650, minNum := 44667, minDen := 100000, statute := "TPDA 1979 Sch. 1: higher of 16.5 % of retail price + £334.58 / 1 000 and £446.67 / 1 000" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-- F(No.2)A 2023 Sch. 7 (from 1.2.2025): pence per litre of alcohol by strength (and, at 3.5-8.5 %, by product). -/
def alcoholPence (g : Good) (abvBp : Int) : Int :=
  if abvBp < 350 then 961
  else if abvBp < 850 then (if g == .beer then 2178 else 2567)
  else if abvBp ≤ 2200 then 2954 else 3279

def alcoholDuty (s : Spend) : Int := divR .down (s.quantity * s.abvBp * alcoholPence s.good s.abvBp) (BP * 1000 * 100)

def alcoholCharges (xs : List Spend) : List Charge :=
  (xs.filter fun s => s.good == .beer || s.good == .wine || s.good == .spirits).map fun s =>
    charge .excise "Alcohol duty" s.quantity id (fun _ => alcoholDuty s) (event := s.good.name) (bearer := .consumer)
      (statute := "F(No.2)A 2023 s. 48, Sch. 7 (rates from 1.2.2025)")

set_option linter.unusedVariables false in
/-- 2025 fix (builder 5, research reviewer I c2025/uk.json entry 4): hydrocarbon oil duty on unleaded petrol and heavy oil
(diesel), £0.5795 less the 8.63 % rebate of S.I. 2022/365 = £0.5295 a litre for all of 2025 and 2026. -/
def hoRules : List ExciseRule :=
  [{ good := .petrol, name := "Hydrocarbon oil duty (unleaded petrol)", perUnitNum := 5295, perUnitDen := 10000, statute := "HODA 1979 s. 6 (1A) (a), (c) £0.5795 a litre less 8.63 % (S.I. 2022/365 art. 3 (1), Table A rows (a), (c)), in force all 2025 (S.I. 2025/228) and 2026 (S.I. 2026/164 art. 3 as amended by S.I. 2026/555): £0.5295 a litre" },
   { good := .diesel, name := "Hydrocarbon oil duty (heavy oil)", perUnitNum := 5295, perUnitDen := 10000, statute := "HODA 1979 s. 6 (1A) (a), (c) £0.5795 a litre less 8.63 % (S.I. 2022/365 art. 3 (1), Table A rows (a), (c)), in force all 2025 (S.I. 2025/228) and 2026 (S.I. 2026/164 art. 3 as amended by S.I. 2026/555): £0.5295 a litre" }]

/-- TPDA1979Schedule1item1; FinanceAct2025s65(1),(3),effective30Oct2024: higher of16.5%retail plus334.58GBP/1000 or446.67GBP/1000; preserve fractions until finalreport
https://www.legislation.gov.uk/ukpga/1979/7/schedule/1/2025-07-01
The specific and retail components are combined before final whole-currency reporting. -/
def cigaretteDue2025 (s : Spend) (date : String := "") : Int :=
  -- FA 2025 s. 65(1) (from 30 Oct 2024): 16.5 % + GBP 334.58 /1000, minimum GBP 446.67 /1000; FA 2026 s. 90(1),(3)
  -- (from 6pm 26 November 2025): 16.5 % + GBP 353.50 /1000, minimum GBP 471.93 /1000. Each table's higher-of on the
  -- whole line. A dated line takes the table in force on its date (FA 2026 s. 90(3): 6pm on 26 Nov 2025; a line dated
  -- 26 Nov is read as before 6pm, the hour not being given). An undated line is weighted by the hours of the 2025-26 tax
  -- year (8,760 h: 5,634 h to 6pm 26 Nov 2025; 3,126 h after), one final floor; stated assumption: spread evenly.
  let q := pos s.quantity
  let a := pos s.amount
  let earlier := max (q * 33458 * 10000 + a * 1650 * 100000 * 1000) (q * 44667 * 10000)
  let later := max (q * 35350 * 10000 + a * 1650 * 100000 * 1000) (q * 47193 * 10000)
  let den := 100000 * 1000 * 10000
  if (dayOfYear? 2025 date).isSome then
    (if date < "2025-11-27" then divR .down earlier den else divR .down later den)
  else divR .down (5634 * earlier + 3126 * later) (8760 * den)

def cigaretteCharges (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .cigarettes)
  if g.year != 2025 then excise.charges lines else
  ((consumptionX g).filter fun (s, _) => s.good == .cigarettes).map fun (s, x) => charge .excise "Tobacco products duty (cigarettes)" s.quantity id
    (fun _ => cigaretteDue2025 s x.date.text) (event := "cigarettes") (bearer := .consumer)
    (statute := "TPDA 1979 Sch. 1 item 1: FA 2025 s. 65(1) (16.5 % + 334.58 GBP/1000, min 446.67) to 6pm 26 Nov 2025; FA 2026 s. 90(1),(3) (16.5 % + 353.50 GBP/1000, min 471.93) after; dated line: the table in force on its date; undated: hours in force in the 2025-26 tax year (5634/8760, 3126/8760); one final floor; one final floor")

def families : List Family :=
  [{ name := "5111 VAT, 5121 tobacco and alcohol duty", id := some UkGlobal.FamilyIds.fam5111Vat5121TobaccoAndAlcoholDuty, covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ businessCharges g
       ++ excise.charges (g.consumption.filter (fun s => s.good != .cigarettes))
       ++ cigaretteCharges g
       ++ alcoholCharges g.consumption },
   { name := "5121 hydrocarbon oil duty", id := some UkGlobal.FamilyIds.fam5121HydrocarbonOilDuty, covers := [.excise],
     run := fun _ g _ => exciseRuleCharges hoRules g }]

def absent : List Absent :=
  []

def notes : List String := ["UK 5111/5121: legislation.gov.uk point-in-time 2025-07-01"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && flatActive g && !g.company.sales.isEmpty && !flatReady g then
    ["5111 grade C:2025 authorised flatRate period requires statutory VAT-inclusive turnover, supported category and explicit limited-cost/new-registration status; input claims, exports and unresolved period changes unpriced"] else []) ++
  (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits) then ["alcohol duty at the rates from 1 February 2025 (Jan 2025: earlier Sch. 7); draught relief (s. 50) and small producer relief not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .food || s.good == .restaurants) then ["food zero-rated as Sch. 8 Group 1 (catering, confectionery, soft drinks and other excepted items are standard-rated: give them as restaurants/other)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 120 } == 20
#guard vat.embedded { good := .electricity, amount := 105 } == 5
#guard vat.embedded { good := .food, amount := 100 } == 0
#guard vat.net { turnover := 90000, sales := [{ good := .other, net := 90000 }] } == 0
#guard vat.net { turnover := 90001, sales := [{ good := .other, net := 90001 }] } == 18000
-- 1 000 cigarettes at £600: 99 + 334 < 446 (the minimum binds); at £1 000: 165 + 334
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise.duty { good := .cigarettes, amount := 600, quantity := 1000000 } == 446
#guard excise.duty { good := .cigarettes, amount := 1000, quantity := 1000000 } == 499
#guard alcoholDuty { good := .beer, amount := 400, quantity := 100000, abvBp := 500 } == 108
#guard alcoholDuty { good := .wine, amount := 900, quantity := 100000, abvBp := 1200 } == 354
#guard alcoholDuty { good := .spirits, amount := 2500, quantity := 100000, abvBp := 4000 } == 1311


-- 2025 fix guards (builder 5): HODA s. 6 (1A) 57.95p less 8.63 % = 52.95p (unleaded petrol, heavy oil)
-- Preserve fractional pure-alcohol millilitres through the statutory per-litre calculation.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard alcoholDuty { good := .beer, amount := 79, quantity := 20637, abvBp := 690 } == 31
#guard alcoholDuty { good := .wine, amount := 1177, quantity := 112444, abvBp := 1120 } == 372
#guard alcoholDuty { good := .spirits, amount := 19, quantity := 743, abvBp := 3700 } == 9
#guard alcoholDuty { good := .spirits, amount := 494, quantity := 20905, abvBp := 4260 } == 292
#guard alcoholDuty { good := .spirits, amount := 642, quantity := 19455, abvBp := 4170 } == 266

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard hoRules.map (·.perUnitNum) == [5295, 5295]
#guard hoRules.map (·.perUnitDen) == [10000, 10000]
#guard (5795 * (10000 - 863) + 5000) / 10000 == 5295
#guard hoRules.all (fun r : ExciseRule => r.validFrom == none && r.validTo == none)

end UkGlobal.Consumption

-- B4 excise statute tests: begin (expected values: the specific rate printed in the saved official text x a round quantity, arithmetic only; not the model's output)
-- provenance: statute (law/tpda_sch1_2025-07-01.txt: "Rates) Order 2020 (S.I. 2020/1256) , arts. 1 , 2 , Sch. [ F1 TABLE 1 Cigarettes An amount equal to the higher of— (a) 16.5% of the retail price plus £334.58 per thousand cigarettes, or (b) £446.67", quoted; 334.58 £ per thousand cigarettes (plus 16.5 % of the retail price)): 100,000 sticks x 0.33458 = 33,458.00000
#guard (UkGlobal.Consumption.excise.rates[0]!).specific { good := .cigarettes, amount := 0, quantity := 100000000 } == 33458
-- B4 excise statute tests: end
