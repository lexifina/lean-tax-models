import DeGlobal.EstateFacts
import DeGlobal.EstateBusinessExtra
import DeGlobal.EstateExtended
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Optional acquisition components before personal allowances or final tax.
ErbStG §§7(1) Nr.1,10(1),(6) (2020),13a(1)-(3),(6),(9),13d(1),(2).
Read official legislation and the historical 2020 legislation published in
https://erbsth.bundesfinanzministerium.de/erbsth/2020/home.html
https://www.gesetze-im-internet.de/erbstg_1974/__7.html
https://www.gesetze-im-internet.de/erbstg_1974/__10.html
https://www.gesetze-im-internet.de/erbstg_1974/__13a.html
https://www.gesetze-im-internet.de/erbstg_1974/__13d.html
Values already assessed for property, usufruct, eligible business assets and
the §13a(9) restriction discount are input valuations. Other valuation stages
are separate. These outputs are component amounts, never additional tax charges.
-/
namespace DeGlobal.EstateComponents
open TaxKernel TaxKernel.Global Lean

def replaceField (j : Json) (key : String) (v : Json) : Json :=
  match j with
  | .obj fields => Json.mkObj ((fields.toList.filter (fun p => p.1 != key)) ++ [(key,v)])
  | _ => j

def estateCosts (raw : Json) : Int :=
  if TaxKernel.K.«deEstateLawYear».int raw 2025 == 2020 then 10300 else 15000

/-- ErbStG § 13d (1): "mit 90 Prozent ihres Werts anzusetzen" (percent). -/
def wohnAnsatzPct13d : Int := 90

def propertyNet (r : Json) : Option Int :=
  if !TaxKernel.K.«qualifiedResidentialProperty».bool r false then none else
    let value := pos (TaxKernel.K.«propertyValue».int r)
    let usufruct := if TaxKernel.K.«usufructIncludedInValue».bool r false then 0
                    else pos (TaxKernel.K.«usufructCapital».int r)
    some (divR .down (pos (value - pos (TaxKernel.K.«specificDebt».int r) - usufruct) * wohnAnsatzPct13d) 100)

def businessAsset (a : Json) : Json :=
  if !TaxKernel.K.«eligibleBusiness».bool a false then a else
    replaceField a "value" (toJson (divR .down
      (pos (TaxKernel.K.«value».int a) * (100 - TaxKernel.K.«assessedPreDiscountPercent».int a 0)) 100))

def businessComponent (r : Json) : Option Int :=
  let aa := TaxKernel.K.«deEstateAssets».arr r
  if TaxKernel.K.«businessOptionRelief».bool r false || aa.isEmpty ||
    !aa.all (fun a => TaxKernel.K.«value».int a 0 >= 0 &&
      TaxKernel.K.«assessedPreDiscountPercent».int a 0 >= 0 &&
      TaxKernel.K.«assessedPreDiscountPercent».int a 0 <= 30 &&
      TaxKernel.K.«excessWithdrawals».int a 0 >= 0 &&
      TaxKernel.K.«excessWithdrawals».int a 0 <= TaxKernel.K.«value».int a 0 &&
      TaxKernel.K.«disposalYear».int a 0 >= 0 && TaxKernel.K.«disposalYear».int a 0 <= 5 &&
      !(TaxKernel.K.«disposalYear».int a 0 != 0 && TaxKernel.K.«excessWithdrawals».int a 0 != 0)) then none else
    let bb := aa.map businessAsset
    let rr := replaceField r "deEstateAssets" (Json.arr bb)
    let v := isum (bb.toList.map (fun a => pos (TaxKernel.K.«value».int a)))
    if v > 26000000 then none else
      let holdAmount := EstateFacts.businessTaxable rr + pos (TaxKernel.K.«cash».int r)
      let payroll := TaxKernel.K.«observedPayrollPercent».int r (-1)
      if payroll < 0 then some holdAmount else
        if TaxKernel.K.«payrollEmployeesBand».str r != "over15" || bb.size != 1 || v < 3000000 then none else
          let payrollExemption := divR .down (v * 85 * clamp 0 400 payroll) 40000
          some (max holdAmount (v - payrollExemption + pos (TaxKernel.K.«cash».int r)))

def distributionComponent (raw r : Json) : Option Int :=
  let den := TaxKernel.K.«shareDen».int r 0
  let num := TaxKernel.K.«shareNum».int r 0
  let property := pos (TaxKernel.K.«propertyValue».int r)
  if !TaxKernel.K.«qualifiedResidentialProperty».bool r false || den <= 0 || num <= 0 || num > den then none else
    let originalPropertyShare := divR .down (property * num) den
    let received := clamp 0 property (TaxKernel.K.«propertyReceivedValue».int r)
    let compensation := pos (TaxKernel.K.«compensationFromEstate».int r)
    let eligibleValue := min originalPropertyShare received +
      min (pos (received - originalPropertyShare)) compensation
    let exemption := divR .down (eligibleValue * 10) 100
    let debtShare := divR .down (pos (TaxKernel.K.«specificDebt».int r) * num) den
    let nonDeductibleDebt := if originalPropertyShare == 0 then 0 else
      divR .down (debtShare * exemption) originalPropertyShare
    let costs := if TaxKernel.K.«includeEstateCostAllowance».bool r false then estateCosts raw else 0
    let netShare := divR .down
      (pos (property + pos (TaxKernel.K.«cash».int r) - pos (TaxKernel.K.«specificDebt».int r) - costs) * num) den
    some (pos (netShare - exemption + nonDeductibleDebt))

/-- ErbStG § 13c (1) S. 1: the limit "von 26 Millionen Euro". -/
def grenze13c : Int := 26000000
/-- ErbStG § 13c (1) S. 1: "um jeweils einen Prozentpunkt für jede vollen 750 000 Euro". -/
def schritt13c : Int := 750000
/-- ErbStG § 13c (1) S. 2: "ab einem Erwerb ... in Höhe von 90 Millionen Euro ein Verschonungsabschlag nicht mehr gewährt". -/
def optionEnde13c : Int := 90000000
/-- ErbStG § 13a (1) S. 1: "zu 85 Prozent steuerfrei (Verschonungsabschlag)"; § 13a (10) Nr. 1: "100 Prozent" (percent). -/
def regelPct13a : Int := 85
def optionPct13a : Int := 100

/-- ErbStG §13c(1),(2): conditional initial relief on stated eligible
business valuations; aggregate includes the earlier gifts at their earlier
values. Each full 750,000 EUR above 26 million reduces relief by one percentage
point. The option ceases at 90 million. Holding/payroll and §28a are separate.
Current and historical2020 text read:
https://www.gesetze-im-internet.de/erbstg_1974/__13c.html -/
def largeBusinessComponent (r : Json) : Option Int :=
  let v := TaxKernel.K.«eligibleValue».int r 0
  let aggregate := TaxKernel.K.«aggregateEligibleValue».int r 0
  let option := TaxKernel.K.«optionRelief».bool r false
  if v < 0 || aggregate < v || !TaxKernel.K.«eligibleReliefAssessment».bool r false then none else
    if aggregate <= grenze13c then
      if option then some 0 else
        if v < 3000000 then none else some (v - divR .down (v * regelPct13a) 100)
    else
      let reduction := divR .down (aggregate - grenze13c) schritt13c
      let rate := if option && aggregate >= optionEnde13c then 0
                  else pos ((if option then optionPct13a else regelPct13a) - reduction)
      some (v - divR .down (v * rate) 100)

def amount (raw r : Json) : Option Int :=
  match TaxKernel.K.«kind».str r with
  | "giftNet7" | "acquisition10" =>
    let usufruct := if TaxKernel.K.«usufructIncludedInValue».bool r false then 0
                    else pos (TaxKernel.K.«usufructCapital».int r)
    some (pos (TaxKernel.K.«assetValue».int r - pos (TaxKernel.K.«specificDebt».int r) - usufruct))
  | "businessNetDebt10" =>
    let v := isum ((EstateFacts.assets r).map EstateFacts.assetValue)
    if v <= 26000000 && TaxKernel.K.«specificBusinessDebt».int r 0 >= 0 && TaxKernel.K.«specificBusinessDebt».int r 0 <= v then some (EstateFacts.netAcquisition r) else none
  | "propertyNet13d" => propertyNet r
  | "business13a" => businessComponent r
  | "largeBusiness13c" => largeBusinessComponent r
  | "businessFinance13b" | "businessWithdrawals13a" | "businessExchange13a" | "acquiredShareDisposed13a" | "businessCompensation13b" | "businessEligible13a" | "businessSignedNet13b" => EstateBusinessExtra.amount r
  | "largeEstateNet10" | "largeEstateEligibleNet28a" | "largeEstateEligibleTax28a" | "largeEstateAvailable28a" | "largeEstateRemission28a" | "foreignCreditLimit21" | "foreignTaxAfterFullCreditLimit21" => EstateExtended.component raw r
  | "distribution13d" => distributionComponent raw r
  | _ => none

def componentJson (raw r : Json) : Json :=
  let header := [("requestId",toJson (TaxKernel.K.«requestId».str r)),("kind",toJson (TaxKernel.K.«kind».str r))]
  match amount raw r with
  | none => Json.mkObj (header ++ [("status",toJson "unsupported")])
  | some v => Json.mkObj (header ++ [("status",toJson "computed"),("amount",toJson v),
      ("statute",toJson (if ["businessFinance13b", "businessWithdrawals13a", "businessExchange13a", "acquiredShareDisposed13a", "businessCompensation13b", "businessEligible13a", "businessSignedNet13b"].contains (TaxKernel.K.«kind».str r) then s!"ErbStG §§3(1) Nr.2,13a(1),(2),(6) Nr.3/Nr.4,13b(2),(4) Nr.5; legal year {TaxKernel.K.«deEstateLawYear».int raw 2025}; separately assessed initial acquisition component, financial allowance conditional on principal business qualification; listed transactions before additional contribution adjustments; holding/payroll and final tax separate" else if ["largeEstateNet10", "largeEstateEligibleNet28a", "largeEstateEligibleTax28a", "largeEstateAvailable28a", "largeEstateRemission28a", "foreignCreditLimit21", "foreignTaxAfterFullCreditLimit21"].contains (TaxKernel.K.«kind».str r) then s!"ErbStG §§10(1),(5),(6) (2020),13(1) Nr.4c,13a(9),16,19,21,28a(1),(2),(8); legal year {TaxKernel.K.«deEstateLawYear».int raw 2025}; conditional initial assessment component; exact asset ratio and whole-EUR floor; final qualification separate" else s!"ErbStG §§7(1) Nr.1,10(1),(6) (2020),13a(1)-(3),(6),(9),13d(1),(2); legal year {TaxKernel.K.«deEstateLawYear».int raw 2025}; acquisition component before personal allowances or final tax"))])

/-- 2026 conditional initial components. Qualification and statutory valuations
are certified inputs; final tax, debt allocation and later compliance are separate.
Current official ErbStG §§13a,13b,13c,13d,37 read 26 November 2026.
Whole-result input limits preserve exact arithmetic without a payment-rounding rule. -/
def amount2026 (r : Json) : Option Int :=
  match TaxKernel.K.«kind».str r with
  | "largeBusiness13c" =>
    let v := TaxKernel.K.«eligibleValue».int r (-1)
    let aggregate := TaxKernel.K.«aggregateEligibleValue».int r (-1)
    if !(r.getObjValAs? Int "eligibleValue").toOption.isSome ||
      !(r.getObjValAs? Int "aggregateEligibleValue").toOption.isSome ||
      !(r.getObjValAs? Bool "optionRelief").toOption.isSome ||
      v < 0 || v % 100 != 0 || aggregate <= 26000000 || aggregate < v ||
      !TaxKernel.K.«sameDonorHistoryConfirmed».bool r false ||
      !TaxKernel.K.«application13cConfirmed».bool r false ||
      !TaxKernel.K.«initialReliefConditionsConfirmed».bool r false then none
    else largeBusinessComponent r
  | "propertyNet13d" =>
    let v := TaxKernel.K.«propertyValue».int r (-1)
    if !(r.getObjValAs? Int "propertyValue").toOption.isSome ||
      v < 0 || v % 10 != 0 ||
      !TaxKernel.K.«qualifiedResidentialProperty».bool r false ||
      !TaxKernel.K.«residentialConditionsConfirmed».bool r false ||
      TaxKernel.K.«propertyCountry».str r != "DE" ||
      (r.getObjValAs? Int "specificDebt").toOption != some 0 ||
      (r.getObjValAs? Int "usufructCapital").toOption != some 0 then none
    else some (v * wohnAnsatzPct13d / 100)
  | _ => none

def componentJson2026 (raw r : Json) : Json :=
  let header := [("requestId",toJson (TaxKernel.K.«requestId».str r)),("kind",toJson (TaxKernel.K.«kind».str r))]
  let amount := if TaxKernel.K.«deEstateLawYear».int raw (-1) == 2026 &&
    TaxKernel.K.«deEstateEventYear».int raw (-1) == 2026 then amount2026 r else none
  match amount with
  | none => Json.mkObj (header ++ [("status",toJson "unsupported"),
      ("reason",toJson "2026 component requires matching legal/event year and complete certified facts within the stated initial-assessment scope")])
  | some v => Json.mkObj (header ++ [("status",toJson "computed"),("amount",toJson v),
      ("statute",toJson (if TaxKernel.K.«kind».str r == "largeBusiness13c" then
        "ErbStG §§13a(1),(3)-(10),13b(2),13c(1),(2),37; 2026 conditional initial component on certified eligible values, same-transferor history and irrevocable application; earlier-acquisition reassessment, later compliance and final tax separate"
      else "ErbStG §13d(1)-(3),§37(12),(21); 2026 certified German residential rental property value, no debt, usufruct or transfer/partition adjustment; initial value component, not final tax"))])

def attach (c : HouseholdLine) (out : Json) : Json :=
  let requests := TaxKernel.K.«deEstateComponentRequests».arr c.raw
  if c.year == 2026 && !requests.isEmpty then
    replaceField out "deEstateComponents" (Json.arr (requests.map (componentJson2026 c.raw)))
  else if c.year != 2025 || requests.isEmpty ||
    !(TaxKernel.K.«deEstateLawYear».int c.raw 2025 == 2020 || TaxKernel.K.«deEstateLawYear».int c.raw 2025 == 2025) then out
  else replaceField out "deEstateComponents" (Json.arr (requests.map (componentJson c.raw)))

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g =>
      let c := m.route g
      let requests := TaxKernel.K.«deEstateComponentRequests».arr g.raw
      if (g.year != 2025 && g.year != 2026) || requests.isEmpty then c else
        let legalYear := if g.year == 2025 then TaxKernel.K.«deEstateLawYear».int g.raw 2025
          else if (g.raw.getObjVal? TaxKernel.K.«deEstateLawYear».name).isOk then TaxKernel.K.«deEstateLawYear».int g.raw (-1)
          else 2026
        let raw := replaceField
            (replaceField c.raw "deEstateComponentRequests" (Json.arr requests))
            "deEstateLawYear" (toJson legalYear)
        { c with raw := if g.year == 2026 then
            replaceField raw "deEstateEventYear" (toJson (lineWhen none g).eventYear)
          else raw },
    pit := fun args c => attach c (m.pit args c) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem attach_empty (c : HouseholdLine) (out : Json)
    (h : (TaxKernel.K.«deEstateComponentRequests».arr c.raw).isEmpty = true) : attach c out = out := by
  simp [attach, h]

end DeGlobal.EstateComponents

-- B6 statute tests: begin (euros; expected values by arithmetic from the anchored lump sum (DeGlobal/Anchors.lean) and the quoted ErbStG provisions; not the model's output)
/- ErbStG § 10 (5) Nr. 3 S. 2: estate costs 15 000 euros without proof (deaths from 2023); § 13d: 10 % of let
   residential property exempt. Heir of one half: property 1 000 000 (half received: 500 000), cash 100 000, no debt:
   with the lump sum (1 100 000 - 15 000) / 2 = 542 500 less 50 000 = 492 500; without it 550 000 - 50 000 = 500 000. -/
-- provenance: statute (ErbStG § 10 (5) Nr. 3, via anchor anchor_DeGlobal_EstateComponents_estateCosts; § 13d (1))
#guard DeGlobal.EstateComponents.distributionComponent (Lean.Json.mkObj []) (Lean.Json.mkObj [("qualifiedResidentialProperty", true), ("shareNum", 1), ("shareDen", 2), ("propertyValue", 1000000), ("propertyReceivedValue", 500000), ("cash", 100000), ("includeEstateCostAllowance", true)]) == some 492500
#guard DeGlobal.EstateComponents.distributionComponent (Lean.Json.mkObj []) (Lean.Json.mkObj [("qualifiedResidentialProperty", true), ("shareNum", 1), ("shareDen", 2), ("propertyValue", 1000000), ("propertyReceivedValue", 500000), ("cash", 100000)]) == some 500000
-- B6 statute tests: end
