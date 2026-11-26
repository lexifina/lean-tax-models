import DeGlobal.EstateFacts
import DeGlobal.EstateBusinessExtra
import DeGlobal.EstateExtended
import TaxKernel.Global2.MultiYear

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
  if intField raw "deEstateLawYear" 2025 == 2020 then 10300 else 15000

def propertyNet (r : Json) : Option Int :=
  if !boolField r "qualifiedResidentialProperty" false then none else
    let value := pos (intField r "propertyValue")
    let usufruct := if boolField r "usufructIncludedInValue" false then 0
                    else pos (intField r "usufructCapital")
    some (divR .down (pos (value - pos (intField r "specificDebt") - usufruct) * 90) 100)

def businessAsset (a : Json) : Json :=
  if !boolField a "eligibleBusiness" false then a else
    replaceField a "value" (toJson (divR .down
      (pos (intField a "value") * (100 - intField a "assessedPreDiscountPercent" 0)) 100))

def businessComponent (r : Json) : Option Int :=
  let aa := arrField r "deEstateAssets"
  if boolField r "businessOptionRelief" false || aa.isEmpty ||
    !aa.all (fun a => intField a "value" 0 >= 0 &&
      intField a "assessedPreDiscountPercent" 0 >= 0 &&
      intField a "assessedPreDiscountPercent" 0 <= 30 &&
      intField a "excessWithdrawals" 0 >= 0 &&
      intField a "excessWithdrawals" 0 <= intField a "value" 0 &&
      intField a "disposalYear" 0 >= 0 && intField a "disposalYear" 0 <= 5 &&
      !(intField a "disposalYear" 0 != 0 && intField a "excessWithdrawals" 0 != 0)) then none else
    let bb := aa.map businessAsset
    let rr := replaceField r "deEstateAssets" (Json.arr bb)
    let v := isum (bb.toList.map (fun a => pos (intField a "value")))
    if v > 26000000 then none else
      let holdAmount := EstateFacts.businessTaxable rr + pos (intField r "cash")
      let payroll := intField r "observedPayrollPercent" (-1)
      if payroll < 0 then some holdAmount else
        if strField r "payrollEmployeesBand" != "over15" || bb.size != 1 || v < 3000000 then none else
          let payrollExemption := divR .down (v * 85 * clamp 0 400 payroll) 40000
          some (max holdAmount (v - payrollExemption + pos (intField r "cash")))

def distributionComponent (raw r : Json) : Option Int :=
  let den := intField r "shareDen" 0
  let num := intField r "shareNum" 0
  let property := pos (intField r "propertyValue")
  if !boolField r "qualifiedResidentialProperty" false || den <= 0 || num <= 0 || num > den then none else
    let originalPropertyShare := divR .down (property * num) den
    let received := clamp 0 property (intField r "propertyReceivedValue")
    let compensation := pos (intField r "compensationFromEstate")
    let eligibleValue := min originalPropertyShare received +
      min (pos (received - originalPropertyShare)) compensation
    let exemption := divR .down (eligibleValue * 10) 100
    let debtShare := divR .down (pos (intField r "specificDebt") * num) den
    let nonDeductibleDebt := if originalPropertyShare == 0 then 0 else
      divR .down (debtShare * exemption) originalPropertyShare
    let costs := if boolField r "includeEstateCostAllowance" false then estateCosts raw else 0
    let netShare := divR .down
      (pos (property + pos (intField r "cash") - pos (intField r "specificDebt") - costs) * num) den
    some (pos (netShare - exemption + nonDeductibleDebt))

/-- ErbStG §13c(1),(2): conditional initial relief on stated eligible
business valuations; aggregate includes the earlier gifts at their earlier
values. Each full 750,000 EUR above 26 million reduces relief by one percentage
point. The option ceases at 90 million. Holding/payroll and §28a are separate.
Current and historical2020 text read:
https://www.gesetze-im-internet.de/erbstg_1974/__13c.html -/
def largeBusinessComponent (r : Json) : Option Int :=
  let v := intField r "eligibleValue" 0
  let aggregate := intField r "aggregateEligibleValue" 0
  let option := boolField r "optionRelief" false
  if v < 0 || aggregate < v || !boolField r "eligibleReliefAssessment" false then none else
    if aggregate <= 26000000 then
      if option then some 0 else
        if v < 3000000 then none else some (v - divR .down (v * 85) 100)
    else
      let reduction := divR .down (aggregate - 26000000) 750000
      let rate := if option && aggregate >= 90000000 then 0
                  else pos ((if option then 100 else 85) - reduction)
      some (v - divR .down (v * rate) 100)

def amount (raw r : Json) : Option Int :=
  match strField r "kind" with
  | "giftNet7" | "acquisition10" =>
    let usufruct := if boolField r "usufructIncludedInValue" false then 0
                    else pos (intField r "usufructCapital")
    some (pos (intField r "assetValue" - pos (intField r "specificDebt") - usufruct))
  | "businessNetDebt10" =>
    let v := isum ((EstateFacts.assets r).map EstateFacts.assetValue)
    if v <= 26000000 && intField r "specificBusinessDebt" 0 >= 0 && intField r "specificBusinessDebt" 0 <= v then some (EstateFacts.netAcquisition r) else none
  | "propertyNet13d" => propertyNet r
  | "business13a" => businessComponent r
  | "largeBusiness13c" => largeBusinessComponent r
  | "businessFinance13b" | "businessWithdrawals13a" | "businessExchange13a" | "acquiredShareDisposed13a" | "businessCompensation13b" | "businessEligible13a" | "businessSignedNet13b" => EstateBusinessExtra.amount r
  | "largeEstateNet10" | "largeEstateEligibleNet28a" | "largeEstateEligibleTax28a" | "largeEstateAvailable28a" | "largeEstateRemission28a" | "foreignCreditLimit21" | "foreignTaxAfterFullCreditLimit21" => EstateExtended.component raw r
  | "distribution13d" => distributionComponent raw r
  | _ => none

def componentJson (raw r : Json) : Json :=
  let header := [("requestId",toJson (strField r "requestId")),("kind",toJson (strField r "kind"))]
  match amount raw r with
  | none => Json.mkObj (header ++ [("status",toJson "unsupported")])
  | some v => Json.mkObj (header ++ [("status",toJson "computed"),("amount",toJson v),
      ("statute",toJson (if ["businessFinance13b", "businessWithdrawals13a", "businessExchange13a", "acquiredShareDisposed13a", "businessCompensation13b", "businessEligible13a", "businessSignedNet13b"].contains (strField r "kind") then s!"ErbStG §§3(1) Nr.2,13a(1),(2),(6) Nr.3/Nr.4,13b(2),(4) Nr.5; legal year {intField raw "deEstateLawYear" 2025}; separately assessed initial acquisition component, financial allowance conditional on principal business qualification; listed transactions before additional contribution adjustments; holding/payroll and final tax separate" else if ["largeEstateNet10", "largeEstateEligibleNet28a", "largeEstateEligibleTax28a", "largeEstateAvailable28a", "largeEstateRemission28a", "foreignCreditLimit21", "foreignTaxAfterFullCreditLimit21"].contains (strField r "kind") then s!"ErbStG §§10(1),(5),(6) (2020),13(1) Nr.4c,13a(9),16,19,21,28a(1),(2),(8); legal year {intField raw "deEstateLawYear" 2025}; conditional initial assessment component; exact asset ratio and whole-EUR floor; final qualification separate" else s!"ErbStG §§7(1) Nr.1,10(1),(6) (2020),13a(1)-(3),(6),(9),13d(1),(2); legal year {intField raw "deEstateLawYear" 2025}; acquisition component before personal allowances or final tax"))])

def attach (c : Canon) (out : Json) : Json :=
  let requests := arrField c.raw "deEstateComponentRequests"
  if c.year != 2025 || requests.isEmpty ||
    !(intField c.raw "deEstateLawYear" 2025 == 2020 || intField c.raw "deEstateLawYear" 2025 == 2025) then out
  else replaceField out "deEstateComponents" (Json.arr (requests.map (componentJson c.raw)))

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g =>
      let c := m.route g
      let requests := arrField g.raw "deEstateComponentRequests"
      if g.year != 2025 || requests.isEmpty then c else
        { c with raw := (replaceField
            (replaceField c.raw "deEstateComponentRequests" (Json.arr requests))
            "deEstateLawYear" (toJson (intField g.raw "deEstateLawYear" 2025))) },
    pit := fun args c => attach c (m.pit args c) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

theorem attach_empty (c : Canon) (out : Json)
    (h : (arrField c.raw "deEstateComponentRequests").isEmpty = true) : attach c out = out := by
  simp [attach, h]

end DeGlobal.EstateComponents
