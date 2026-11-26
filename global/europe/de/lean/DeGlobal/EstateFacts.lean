import DeGlobal.AssessedEstate

/-!
Optional acquisition asset facts with authority-assessed eligible business
values, ordinary cash, a stated disposal year or qualified excess withdrawals.
ErbStG §§10(1),(5) Nr.3,13a(1),(2),(6),16(1) Nr.2 and Nr.7,19a(1)-(5),19.
Sources read 2026-11-26:
https://www.gesetze-im-internet.de/erbstg_1974/__13a.html
https://www.gesetze-im-internet.de/erbstg_1974/__16.html
https://www.gesetze-im-internet.de/erbstg_1974/__19.html
https://www.gesetze-im-internet.de/erbstg_1974/__19a.html
The 2020 legal-year selector retains the then statutory 10,300 EUR estate cost
allowance read in the official ErbStH 2020 §10 text. Gifts have no estate cost
allowance. Eligible business valuation is supplied, not computed from accounts.
Qualified excess withdrawals are the stated §13a(6) Nr.3 excess, rather than
gross withdrawals. Combined disposal and excess-withdrawal events need separate
asset attribution. Printed tax amounts and percentages are never input facts.
-/
namespace DeGlobal.EstateFacts
open TaxKernel TaxKernel.Global Lean

/-- Restricted 2026 initial assessment: one unlimited-liability acquisition
by a child aged at least 27, one assessed eligible business and ordinary cash.
The certification supplies resolved §§2,10,13a,13b,15-17 conditions; no prior
acquisitions, debts, charter discount, option, existing compliance breach,
other relief, foreign/treaty credit or third-party tax assumption.
Inheritance uses the sole acquirer's one §10(5) Nr.3 amount. Future compliance
is separate. Official current ErbStG and §37 read 26 November 2026. -/
def enabled2026 (g : CanonGlobal) : Bool :=
  g.year == 2026 && g.entity == .household && (lineWhen none g).eventYear == 2026 &&
  (g.raw.getObjValAs? Int "deEstateLawYear").toOption == some 2026 &&
  boolField g.raw "deEstateFacts" false &&
  boolField g.raw "deEstateAssessment2026Confirmed" false &&
  g.transfers.length == 1 && (arrField g.raw "transfers").size == 1 &&
  g.transfers.all (fun t => t.prior.isEmpty && t.relation == .child &&
    t.businessValue == 0 && t.homeValue == 0 &&
    (t.kind == .gift || t.kind == .inheritance)) &&
  (arrField g.raw "transfers").all (fun r =>
    (r.getObjValAs? Int "deTariffClass").toOption == some 1 &&
    strField r "acquisitionScope" == "ordinary16" &&
    (r.getObjValAs? Int "recipientAge").toOption.isSome &&
    intField r "recipientAge" (-1) >= 27 &&
    boolField r "noPriorAcquisitionsConfirmed" false &&
    boolField r "soleAcquirerConfirmed" false &&
    (r.getObjValAs? Int "estateDebts").toOption == some 0 &&
    (r.getObjValAs? Int "specificBusinessDebt").toOption == some 0 &&
    (r.getObjValAs? Bool "businessOptionRelief").toOption == some false &&
    (r.getObjValAs? Bool "businessAllowancePreviouslyUsed").toOption == some false &&
    (r.getObjValAs? Int "cash").toOption.isSome &&
    intField r "cash" (-1) >= 0 && intField r "cash" 0 <= 1000000 &&
    (r.getObjValAs? Int "value").toOption.isSome &&
    (arrField r "deEstateAssets").size == 1 &&
    (arrField r "deEstateAssets").all (fun a =>
      boolField a "eligibleBusiness" false &&
      (a.getObjValAs? Int "value").toOption.isSome &&
      intField a "value" (-1) >= 0 && intField a "value" 0 <= 26000000 &&
      intField a "value" 0 % 2000 == 0 &&
      (a.getObjValAs? Int "disposalYear").toOption == some 0 &&
      (a.getObjValAs? Int "excessWithdrawals").toOption == some 0 &&
      (a.getObjValAs? Int "assessedPreDiscountPercent").toOption == some 0 &&
      intField r "value" (-1) == intField a "value" 0 + intField r "cash" 0))

/-- Restricted 2026 initial inheritance by an unrelated natural person.
The separate certification supplies resolved unlimited-liability, class III
and §§10,13a,13b,15,16 conditions. One eligible business up to EUR1 million
has no taxable residual after §13a(1),(2), so the §19a(3),(4) credit is zero.
No debts, prior acquisitions, other relief or existing compliance breach;
future compliance is separate. Official statute read 26 November 2026. -/
def enabledClassIII2026 (g : CanonGlobal) : Bool :=
  g.year == 2026 && g.entity == .household && (lineWhen none g).eventYear == 2026 &&
  (g.raw.getObjValAs? Int "deEstateLawYear").toOption == some 2026 &&
  boolField g.raw "deEstateFacts" false &&
  boolField g.raw "deEstateClassIII2026Confirmed" false &&
  !(boolField g.raw "deEstateAssessment2026Confirmed" false) &&
  g.transfers.length == 1 && (arrField g.raw "transfers").size == 1 &&
  g.transfers.all (fun t => t.prior.isEmpty && t.relation == .unrelated &&
    t.businessValue == 0 && t.homeValue == 0 && t.kind == .inheritance) &&
  (arrField g.raw "transfers").all (fun r =>
    strField r "kind" == "inheritance" && strField r "relation" == "unrelated" &&
    (r.getObjValAs? Int "deTariffClass").toOption == some 3 &&
    strField r "acquisitionScope" == "ordinary16" &&
    boolField r "noPriorAcquisitionsConfirmed" false &&
    boolField r "soleAcquirerConfirmed" false &&
    (r.getObjValAs? Int "estateDebts").toOption == some 0 &&
    (r.getObjValAs? Int "specificBusinessDebt").toOption == some 0 &&
    (r.getObjValAs? Bool "businessOptionRelief").toOption == some false &&
    (r.getObjValAs? Bool "businessAllowancePreviouslyUsed").toOption == some false &&
    (r.getObjValAs? Int "cash").toOption.isSome &&
    intField r "cash" (-1) >= 0 && intField r "cash" 0 <= 1000000 &&
    (r.getObjValAs? Int "value").toOption.isSome &&
    (arrField r "deEstateAssets").size == 1 &&
    (arrField r "deEstateAssets").all (fun a =>
      boolField a "eligibleBusiness" false &&
      (a.getObjValAs? Int "value").toOption.isSome &&
      intField a "value" (-1) >= 0 && intField a "value" 0 <= 1000000 &&
      intField a "value" 0 % 2000 == 0 &&
      (a.getObjValAs? Int "disposalYear").toOption == some 0 &&
      (a.getObjValAs? Int "excessWithdrawals").toOption == some 0 &&
      (a.getObjValAs? Int "assessedPreDiscountPercent").toOption == some 0 &&
      intField r "value" (-1) == intField a "value" 0 + intField r "cash" 0))

def enabled (g : CanonGlobal) : Bool :=
  enabledClassIII2026 g || enabled2026 g || (g.year == 2025 && boolField g.raw "deEstateFacts" false &&
  (intField g.raw "deEstateLawYear" 2025 == 2020 || intField g.raw "deEstateLawYear" 2025 == 2025) &&
  g.transfers.all (fun t =>
    t.prior.isEmpty && (t.kind == .inheritance || (t.kind == .gift && t.relation == .child))) &&
  (arrField g.raw "transfers").all (fun r =>
    (if strField r "kind" == "gift" then intField r "deTariffClass" 3 == 1
     else (intField r "deTariffClass" 3 == 3 || (intField r "deTariffClass" 3 == 1 && strField r "relation" == "child" && strField r "acquisitionScope" == "ordinary16"))) && intField r "estateDebts" 0 == 0 &&
    intField r "specificBusinessDebt" 0 >= 0 &&
    intField r "specificBusinessDebt" 0 <= isum (((arrField r "deEstateAssets").toList).map (fun a => pos (intField a "value"))) &&
    (intField r "specificBusinessDebt" 0 == 0 ||
      (arrField r "deEstateAssets").all (fun a => strField a "assetType" == "companySharePart" && intField a "disposalYear" 0 == 0 && intField a "excessWithdrawals" 0 == 0)) &&
    !(boolField r "businessOptionRelief" false) &&
    (arrField r "deEstateAssets").all (fun a =>
      intField a "excessWithdrawals" 0 >= 0 &&
      intField a "excessWithdrawals" 0 <= pos (intField a "value") &&
      !(intField a "disposalYear" 0 != 0 && intField a "excessWithdrawals" 0 != 0)) &&
    isum ((((arrField r "deEstateAssets").toList).filter (fun a => boolField a "eligibleBusiness" false)).map
      (fun a => pos (intField a "value"))) <= 26000000))

def assets (r : Json) : List Json := (arrField r "deEstateAssets").toList

def assetValue (a : Json) : Int := pos (intField a "value")

def qualified (a : Json) : Bool :=
  boolField a "eligibleBusiness" false && intField a "disposalYear" 0 == 0

def eligibleResidual (a : Json) : Int :=
  let v := assetValue a - pos (intField a "excessWithdrawals")
  let saleYear := intField a "disposalYear" 0
  let yearsRetained := if saleYear == 0 then 5 else clamp 0 5 (saleYear - 1)
  v - divR .down (v * 85 * yearsRetained) 500

def residual (a : Json) : Int :=
  if !boolField a "eligibleBusiness" false then assetValue a else
    pos (intField a "excessWithdrawals") + eligibleResidual a

def remainingEligible (r : Json) : Int :=
  isum ((assets r).filter qualified |>.map eligibleResidual)

def businessAllowance (r : Json) : Int :=
  if boolField r "businessAllowancePreviouslyUsed" false then 0 else
    pos (150000 - divR .down (pos (remainingEligible r - 150000)) 2)

def businessTaxable (r : Json) : Int :=
  isum ((assets r).map residual) - min (remainingEligible r) (businessAllowance r)

def eligibleTaxable (r : Json) : Int :=
  pos (remainingEligible r - businessAllowance r)

/-- An associated debt of one company-share valuation unit is apportioned
between eligible and other value under ErbStG §10(6) (2020), then reduced by
the eligible taxable/value ratio. Carry both proportions in one rational
expression before conversion to the whole-unit deduction. -/
def deductibleBusinessDebt (r : Json) : Int :=
  let value := isum ((assets r).map assetValue)
  let eligible := isum ((assets r).filter (fun a => boolField a "eligibleBusiness" false) |>.map assetValue)
  if value == 0 then 0 else divR .down
    (pos (intField r "specificBusinessDebt") * (value - eligible + eligibleTaxable r)) value

def netAcquisition (r : Json) : Int :=
  pos (businessTaxable r + pos (intField r "cash") - pos (intField r "estateDebts") - deductibleBusinessDebt r)

def taxable (g : CanonGlobal) (r : Json) : Int :=
  let gift := strField r "kind" == "gift"
  let costs := if gift then 0 else if intField g.raw "deEstateLawYear" 2025 == 2020 then 10300 else 15000
  let allowance := if gift || intField r "deTariffClass" 3 == 1 then 400000 else 20000
  toMultiple .down 100 (pos (netAcquisition r - costs - allowance))

/-- Keep the §19a(3) asset ratio exact. Whole-EUR output floors the final
amount, equivalently rounding the rational credit upwards. -/
def credit (g : CanonGlobal) (r : Json) : Int :=
  let cl := intField r "deTariffClass" 3
  let ti := taxable g r
  let full := AssessedEstate.tax cl ti
  if cl == 1 || netAcquisition r == 0 then 0 else
    min full (divR .up ((full - AssessedEstate.tax 1 ti) * eligibleTaxable r) (netAcquisition r))

def charges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t,k) =>
    let r := (arrField g.raw "transfers").getD k Json.null
    let fullValue := isum ((assets r).map assetValue) + pos (intField r "cash")
    charge .estate (if t.kind == .gift then "Schenkungsteuer" else "Erbschaftsteuer")
      fullValue (fun _ => taxable g r) (AssessedEstate.tax (intField r "deTariffClass" 3))
      (credit := credit g r)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {k+1}")
      (statute := if g.year == 2026 && intField r "deTariffClass" 3 == 3 then
        "ErbStG §§2(1) Nr.1,10(1),(5) Nr.3,13a(1)-(9),13b,15(1),16(1) Nr.7,19(1),(3),19a(3),(4),37; legal year 2026; certified sole unrelated natural-person initial inheritance, one eligible business up to EUR1 million plus ordinary cash; no taxable business residual or preferential credit, debts, prior acquisitions, existing compliance breach or other relief; future compliance separate"
        else if g.year == 2026 then
        "ErbStG §§2(1) Nr.1,10(1),(5) Nr.3,13a(1)-(9),13b,15(1),16(1) Nr.2,17(2),19(1),(3),37; legal year 2026; certified sole adult-child initial assessment, one eligible business plus ordinary cash; no debts, prior acquisitions, existing compliance breach or other relief; future compliance separate"
        else if t.kind == .gift then
        s!"ErbStG §§10(1),13a(1),(2),(6) Nr.3,16(1) Nr.2,19; legal year {intField g.raw "deEstateLawYear" 2025}; eligible-business value and qualified excess withdrawals stated"
        else if intField r "deTariffClass" 3 == 1 then
          s!"ErbStG §§10(1),(5) Nr.3,(6) (2020),13a(1),(2),16(1) Nr.2,19; legal year {intField g.raw "deEstateLawYear" 2025}; eligible/noneligible company values and associated business debt stated; ordinary §16 assessment before §17 support and foreign credits"
        else s!"ErbStG §§10(1),(5) Nr.3,13a(1),(2),(6),16(1) Nr.7,19,19a(1)-(5); legal year {intField g.raw "deEstateLawYear" 2025}; eligible-business values, disposal year and cash stated; exact asset ratio, final whole-EUR floor")
end DeGlobal.EstateFacts
