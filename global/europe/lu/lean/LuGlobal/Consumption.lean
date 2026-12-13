import LuGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.WellFormed
import LuGlobal.ChargeIds

/-!
# LU 2025: Taxe sur la valeur ajoutée (5111); excises not modelled in this pass

Source: Loi TVA, texte coordonné au 1er janvier 2025 (Administration de l'enregistrement, des domaines et de la TVA; official coordinated text, not the authentic Mémorial text), pfi.public.lu PDF (`lu/law/loi_tva_2025-01-01.pdf`); sha256 in `law/SHA256SUMS`.
* art. 39, 3.: "Le taux normal ... est fixé à dix-sept pour cent ... Le taux réduit de la taxe est fixé à huit pour cent ... Le taux super-réduit de la taxe est fixé à trois pour cent ... Le taux intermédiaire de la taxe est fixé à quatorze pour cent"
* annexe A (8 %): "1° Gaz liquéfiés ... 2° Énergie électrique 3° Chaleur fournie au moyen d'un réseau de chauffage ..."; annexe B (3 %): "1° Produits alimentaires destinés à la consommation humaine, à l'exclusion des boissons alcooliques ... 5° Livres, journaux et périodiques ... 7° Distribution d'eau 8° Produits pharmaceutiques ... 9° Services de restaurant ... à l'exclusion ... boissons alcooliques 10° Hébergement ... 11° Transports de personnes"; annexe C (14 %): "1° Vins de raisins frais titrant 13° ou moins ... 2° Combustibles minéraux solides ; huiles minérales ... destinés à être utilisés comme combustibles"
* art. 57bis, 1.: exempt where "le chiffre d'affaires annuel ... n'excède pas le seuil de 50 000 euros"

## FT review (2026-11-21, third pass): gas
Same coordinated text (`lu/law/loi_tva_2025-01-01.txt`), **Annexe A - Liste des biens et services soumis au taux
réduit**: "1° Gaz liquéfiés ou à l'état gazeux, propres au chauffage, à l'éclairage et à l'alimentation de moteurs";
"2° Énergie électrique" (art. 40: taux réduit 8 %). The model had electricity at 8 % and gas at 17 %.


## 5121 Excise duties (alcohol, tobacco, motor and heating fuel) (gap pass, grade B)
Source: European Commission, Taxes in Europe Database (TEDB), LU excise records for the situation on 1 July 2025 (tobacco 4104, alcohol 4102, energy 4103; data supplied by the member state; REST service of the TEDB web application, read 2026-11-21, held as `lu/law/tedb_*.json`).
* TEDB LU manufactured tobacco (1.7.2025): 22.1414 EUR per 1 000 cigarettes + 48.14 % of the retail selling price, at least 144.5 EUR per 1 000
* TEDB LU beer (1.7.2025): 0.7933 EUR per hl and degree Plato
* TEDB LU still wine (1.7.2025): 0 EUR per hl of product
* TEDB LU ethyl alcohol (1.7.2025): 1123.1042 EUR per hl of pure alcohol
* TEDB LU energy products (1.7.2025): unleaded petrol 559.0846 EUR per 1 000 l
* TEDB LU energy products (1.7.2025): gas oil used as propellant 452.55 EUR per 1 000 l
* TEDB LU energy products (1.7.2025): gas oil used as heating fuel (non-business use) 116.96 EUR per 1 000 l
-/

namespace LuGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Taxe sur la valeur ajoutée", standard := 1700, reduced := 800, reduced2 := 1400, superReduced := 300, threshold := 50000,
    classOf := fun gd => match gd with
      | .health | .education | .financial | .insurance | .rent => .exempt
      | .food | .nonAlcoholic | .water | .medicines | .books | .newspapers | .restaurants | .hotels | .transport => .superReduced
      | .electricity | .gas => .reduced
      | .wine | .heatingOil => .reduced2
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Loi modifiée du 12 février 1979 concernant la TVA art. 39 (17 %, 8 %, 3 %, 14 %), art. 40 et annexes A-C, art. 44 (exonérations), art. 57bis (50 000 euros)"

/-- National Luxembourg,2025/2026: TVA57bis(8) permits the ordinary regime;48-54 condition deductions.
Sources/operative French/versions/hashes and input limits: owners/LU/VAT_BUSINESS_SOURCE_REVIEW.json.
All-year ordinary status is supplied, never inferred from current turnover. -/
def ordinaryBusinessScope (g : CanonGlobal) : Bool :=
  let j := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
  let yes := fun k => (j.getObjValAs? Bool k).toOption == some true
  (g.year == 2025 || g.year == 2026) && g.entity == .company &&
    yes "vatOrdinaryRegimeFullYear" && yes "vatAllSuppliesDomestic" &&
    yes "vatStandardRatedSupplies" && yes "vatInputsFullyDeductible" &&
    (j.getObjValAs? Int "vatAnnualAdjustmentsCents").toOption == some 0 &&
    0 < g.company.turnover && isum (g.company.sales.map (·.net)) == g.company.turnover &&
    g.company.sales.all (fun s => 0 < s.net && !s.exported && s.good == .other) &&
    g.company.inputs.all (fun s => 0 ≤ s.net && !s.exported && s.good == .other)

/-- National Luxembourg TVA57/57bis(2)-(7), official2025/2026.
Complete domestic standard-supply facts; no eligibility is inferred from current turnover.
Sources, verbatim French and conditions: owners/LU/VAT_FRANCHISE_SOURCE_REVIEW.json. -/
def domesticFranchiseFacts (g : CanonGlobal) : Bool :=
  let j := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
  let yes := fun k => (j.getObjValAs? Bool k).toOption == some true
  let no := fun k => (j.getObjValAs? Bool k).toOption == some false
  (g.year == 2025 || g.year == 2026) && g.entity == .company &&
    yes "vatEstablishedInLuxembourg" && no "vatGroupRegime" && no "vatAgriculturalFlatRate" &&
    no "vatArticle45Option" && no "vatOccasionalTaxpayer" && no "vatNewTransportDeliveries" &&
    no "vatInvestmentDisposals" && yes "vatAllSuppliesDomestic" &&
    yes "vatStandardRatedSupplies" && yes "vatAllInputsDomestic" &&
    (j.getObjValAs? Int "vatAnnualAdjustmentsCents").toOption == some 0 &&
    0 < g.company.turnover && isum (g.company.sales.map (·.net)) == g.company.turnover &&
    g.company.sales.all (fun s => 0 < s.net && !s.exported && s.good == .other) &&
    g.company.inputs.all (fun s => 0 ≤ s.net && !s.exported && s.good == .other)

/-- TVA57bis(1),(5),(6): previous-year limit50000; current-year margin10percent.
Full-year national franchise is supplied, with no ordinary option in force. -/
def nationalFranchiseScope (g : CanonGlobal) : Bool :=
  let j := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
  let prior := (j.getObjValAs? Int "priorVatDomesticTurnover").toOption
  domesticFranchiseFacts g &&
    (j.getObjValAs? Bool "vatNationalFranchiseFullYear").toOption == some true &&
    (j.getObjValAs? Bool "vatOrdinaryRegimeFullYear").toOption == some false &&
    prior.any (fun p => 0 ≤ p && p ≤ 50000) &&
    100 * g.company.turnover ≤ 110 * 50000

/-- TVA57bis(6), first paragraph: a previous-year excess excludes the franchise
throughout this year. Ordinary input deductions additionally require48-54 eligibility. -/
def priorThresholdOrdinaryScope (g : CanonGlobal) : Bool :=
  let j := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
  domesticFranchiseFacts g &&
    (j.getObjValAs? Int "priorVatDomesticTurnover").toOption.any (fun p => 50000 < p) &&
    (j.getObjValAs? Bool "vatInputsFullyDeductible").toOption == some true

def businessVatCharge (g : CanonGlobal) : Charge :=
  if ordinaryBusinessScope g then
    ({ vat with threshold := 0 }).businessCharge g.company
      (vatStatute ++ "; TVA57bis(8),48-54: supplied full-year ordinary domestic standard regime and eligible deductions; no annual adjustment. Official coordinated2025/2026, owners/LU/VAT_BUSINESS_SOURCE_REVIEW.json")
  else if nationalFranchiseScope g then
    charge .vat vat.name (isum (g.company.sales.map (·.net))) (fun _ => 0) (fun _ => 0)
      (eventTag := some .supplies) (bearer := .consumer)
      (statute := "TVA57bis(1),(5),(6): supplied full-year national franchise; prior-year domestic turnover <=50000,current <=110percent of50000; output exemption,no input deduction. Official2025/2026, owners/LU/VAT_FRANCHISE_SOURCE_REVIEW.json")
  else if priorThresholdOrdinaryScope g then
    ({ vat with threshold := 0 }).businessCharge g.company
      (vatStatute ++ "; TVA57bis(6),48-54: prior-year domestic turnover exceeded50000; franchise excluded for the entire current year; supplied eligible input deductions. Official2025/2026, owners/LU/VAT_FRANCHISE_SOURCE_REVIEW.json")
  else vat.businessCharge g.company vatStatute

def businessVatNotes (g : CanonGlobal) : List String :=
  if g.entity != .company || !(g.company.sales.any (fun s => 0 < s.net)) then [] else
  if ordinaryBusinessScope g then
    ["Business VAT uses supplied full-year ordinary domestic standard-rated status and fully deductible input facts; the small-enterprise turnover estimate does not apply. Existing line whole-currency reporting is retained; no immediate cash refund is inferred."]
  else if nationalFranchiseScope g then
    ["Business VAT uses supplied full-year national franchise facts, previous/current domestic turnover and excluded-regime declarations. Domestic output supplies are exempt and input VAT is not deducted; other VAT liabilities and midyear cessation are outside this branch."]
  else if priorThresholdOrdinaryScope g then
    ["Business VAT applies the ordinary domestic standard rate: prior-year domestic turnover exceeded the statutory franchise threshold, excluding the franchise for this entire year. Supplied eligible input deductions are included; a contradictory franchise-status declaration does not establish an exemption. Existing whole-currency reporting and net-credit timing remain approximations."]
  else
    ["Business VAT retains the annual turnover estimate: statutory franchise eligibility, prior-year domestic turnover, excluded regimes, ordinary option and midyear cessation are not established. A supplied ordinary-regime branch requires complete domestic standard-rated sales, eligible inputs and zero annual adjustment facts."]

def excise : Excise :=
  { rates := [
      { good := .cigarettes, name := "Excise duty on cigarettes", chargeId := some LuGlobal.ChargeIds.ExciseDutyOnCigarettes, perUnitNum := 110707, perUnitDen := 5000000, adValoremBp := 4814, minNum := 289, minDen := 2000, statute := "TEDB LU manufactured tobacco (1.7.2025): 22.1414 EUR per 1 000 cigarettes + 48.14 % of the retail selling price, at least 144.5 EUR per 1 000" },
      { good := .wine, name := "Excise duty on still wine", statute := "TEDB LU still wine (1.7.2025): 0 EUR per hl of product" },
      { good := .spirits, name := "Excise duty on ethyl alcohol", chargeId := some LuGlobal.ChargeIds.ExciseDutyOnEthylAlcohol, perUnitNum := 5615521, perUnitDen := 500000, onPureAlcohol := true, statute := "TEDB LU ethyl alcohol (1.7.2025): 1123.1042 EUR per hl of pure alcohol" },
      { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 2795423, perUnitDen := 5000000, statute := "TEDB LU energy products (1.7.2025): unleaded petrol 559.0846 EUR per 1 000 l" },
      { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 9051, perUnitDen := 20000, statute := "TEDB LU energy products (1.7.2025): gas oil used as propellant 452.55 EUR per 1 000 l" },
      { good := .heatingOil, name := "Excise duty on gas oil used as heating fuel (non-business use)", chargeId := some LuGlobal.ChargeIds.ExciseDutyOnGasOilUsedAsHeatingFuelNonBu, perUnitNum := 731, perUnitDen := 6250, statute := "TEDB LU energy products (1.7.2025): gas oil used as heating fuel (non-business use) 116.96 EUR per 1 000 l" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-- TEDB LU beer (1.7.2025): 0.7933 EUR per hl and degree Plato (kernel 2.1 `ExciseRule`, line field "platoBp"). -/
def gxBeerRule : ExciseRule :=
  { good := .beer, name := "Excise duty on beer", perPlatoNum := 7933, perPlatoDen := 1000000,   statute := "TEDB LU beer (1.7.2025): 0.7933 EUR per hl and degree Plato" }

/-- Loi du17decembre2010 article8(1)-(4): common/advalorem/specific/autonomous components are cumulative, subject to totalminimum; article8(9) delegates updatedrates. Read originalstatute structure and officialCustoms2025table:22.1414EUR/1000 +48.14percent designatedretail, minimum144.50EUR/1000. Existing2025rates preserved; combine components before whole-EUR reporting.
https://data.legilux.public.lu/eli/etat/leg/loi/2010/12/17/n2/jo/fr/pdf ; https://douanes.public.lu/content/dam/douanes/fr/accises/taux-accises-lu-01012025.pdf
The specific and retail components are combined before final whole-currency reporting. -/
def cigaretteDue2025 (s : Spend) : Int :=
  let ordinary := divR .down (pos s.quantity * 110707 * 10000 + pos s.amount * 4814 * 5000000 * 1000) (5000000 * 1000 * 10000)
  let minimum := divR .down (pos s.quantity * 289) (2000 * 1000)
  max ordinary minimum

def cigaretteCharges (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .cigarettes)
  if g.year != 2025 then excise.charges lines else
  lines.map fun s => charge .excise "Excise duty on cigarettes" s.quantity id
    (fun _ => cigaretteDue2025 s) (event := "cigarettes") (bearer := .consumer) (chargeId := some LuGlobal.ChargeIds.ExciseDutyOnCigarettes)
    (statute := "Loi du17decembre2010 article8(1)-(4): common/advalorem/specific/autonomous components are cumulative, subject to totalminimum; article8(9) delegates updatedrates. Read originalstatute structure and officialCustoms2025table:22.1414EUR/1000 +48.14percent designatedretail, minimum144.50EUR/1000. Existing2025rates preserved; combine components before whole-EUR reporting.; https://data.legilux.public.lu/eli/etat/leg/loi/2010/12/17/n2/jo/fr/pdf ; https://douanes.public.lu/content/dam/douanes/fr/accises/taux-accises-lu-01012025.pdf")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Taxe sur la valeur ajoutée", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [businessVatCharge g] else [])
       ++ excise.charges (g.consumption.filter (fun s => s.good != .cigarettes))
       ++ cigaretteCharges g
       ++ exciseRuleCharges [gxBeerRule] g }]

def absent : List Absent :=
  []

def notes : List String := ["LU 5111: texte coordonné 2025-01-01 (to the loi du 20 décembre 2024)", "LU 5121 gap pass: Excise duties (alcohol, tobacco, motor and heating fuel) (B, TEDB situation on 1.7.2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  businessVatNotes g ++
  (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies taken from the act's structure (EU/EEA standard exemptions), not quoted item by item"] else [])
  ++ (if g.consumption.any (fun s => s.good == .wine) then ["wine taken at 14 % (annexe C 1°: still wine of 13 % vol or less; sparkling and stronger wine 17 %)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .clothing) then ["children's clothing (annexe B 6°, 3 %) not separated: clothing at 17 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .cigarettes || s.good == .beer || s.good == .wine || s.good == .spirits) then ["excise (Loi du 17 décembre 2010 fixant les droits d'accise (not read)) not modelled in this pass"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["5121 Excise duty on beer: charged by the line's \"platoBp\" (degree Plato x 100); a beer line without it bears no beer duty"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 LU: excise on electricity, natural gas and tobacco other than cigarettes not modelled (gap pass)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 11700 } == 1700
#guard vat.embedded { good := .electricity, amount := 10800 } == 800
#guard vat.embedded { good := .wine, amount := 11400 } == 1400
#guard vat.embedded { good := .food, amount := 10300 } == 300
#guard vat.net { turnover := 50000, sales := [{ good := .other, net := 50000 }] } == 0
#guard vat.embedded { good := .gas, amount := 108 } == 8
#guard gxBeerRule.dutyOn { good := .beer, amount := 300, quantity := 100000 } { platoBp := 1200 } == 9
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 2429
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 0
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 449
#guard excise.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 559
#guard excise.duty { good := .diesel, amount := 1600, quantity := 1000000 } == 452
#guard excise.duty { good := .heatingOil, amount := 1000, quantity := 1000000 } == 116

end LuGlobal.Consumption
