import DeGlobal.AssessedEstate
import TaxKernel.Keys
import TaxKernel.KeyRead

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
  TaxKernel.K.«deEstateFacts».bool g.raw false &&
  TaxKernel.K.«deEstateAssessment2026Confirmed».bool g.raw false &&
  g.transfers.length == 1 && (TaxKernel.K.«transfers».arr g.raw).size == 1 &&
  g.transfers.all (fun t => t.prior.isEmpty && t.relation == .child &&
    t.businessValue == 0 && t.homeValue == 0 &&
    (t.kind == .gift || t.kind == .inheritance)) &&
  (TaxKernel.K.«transfers».arr g.raw).all (fun r =>
    (r.getObjValAs? Int "deTariffClass").toOption == some 1 &&
    TaxKernel.K.«acquisitionScope».str r == "ordinary16" &&
    (r.getObjValAs? Int "recipientAge").toOption.isSome &&
    TaxKernel.K.«recipientAge».int r (-1) >= 27 &&
    TaxKernel.K.«noPriorAcquisitionsConfirmed».bool r false &&
    TaxKernel.K.«soleAcquirerConfirmed».bool r false &&
    (r.getObjValAs? Int "estateDebts").toOption == some 0 &&
    (r.getObjValAs? Int "specificBusinessDebt").toOption == some 0 &&
    (r.getObjValAs? Bool "businessOptionRelief").toOption == some false &&
    (r.getObjValAs? Bool "businessAllowancePreviouslyUsed").toOption == some false &&
    (r.getObjValAs? Int "cash").toOption.isSome &&
    TaxKernel.K.«cash».int r (-1) >= 0 && TaxKernel.K.«cash».int r 0 <= 1000000 &&
    (r.getObjValAs? Int "value").toOption.isSome &&
    (TaxKernel.K.«deEstateAssets».arr r).size == 1 &&
    (TaxKernel.K.«deEstateAssets».arr r).all (fun a =>
      TaxKernel.K.«eligibleBusiness».bool a false &&
      (a.getObjValAs? Int "value").toOption.isSome &&
      TaxKernel.K.«value».int a (-1) >= 0 && TaxKernel.K.«value».int a 0 <= 26000000 &&
      TaxKernel.K.«value».int a 0 % 2000 == 0 &&
      (a.getObjValAs? Int "disposalYear").toOption == some 0 &&
      (a.getObjValAs? Int "excessWithdrawals").toOption == some 0 &&
      (a.getObjValAs? Int "assessedPreDiscountPercent").toOption == some 0 &&
      TaxKernel.K.«value».int r (-1) == TaxKernel.K.«value».int a 0 + TaxKernel.K.«cash».int r 0))

/-- Restricted 2026 initial inheritance by an unrelated natural person.
The separate certification supplies resolved unlimited-liability, class III
and §§10,13a,13b,15,16 conditions. One eligible business up to EUR1 million
has no taxable residual after §13a(1),(2), so the §19a(3),(4) credit is zero.
No debts, prior acquisitions, other relief or existing compliance breach;
future compliance is separate. Official statute read 26 November 2026. -/
def enabledClassIII2026 (g : CanonGlobal) : Bool :=
  g.year == 2026 && g.entity == .household && (lineWhen none g).eventYear == 2026 &&
  (g.raw.getObjValAs? Int "deEstateLawYear").toOption == some 2026 &&
  TaxKernel.K.«deEstateFacts».bool g.raw false &&
  TaxKernel.K.«deEstateClassIII2026Confirmed».bool g.raw false &&
  !(TaxKernel.K.«deEstateAssessment2026Confirmed».bool g.raw false) &&
  g.transfers.length == 1 && (TaxKernel.K.«transfers».arr g.raw).size == 1 &&
  g.transfers.all (fun t => t.prior.isEmpty && t.relation == .unrelated &&
    t.businessValue == 0 && t.homeValue == 0 && t.kind == .inheritance) &&
  (TaxKernel.K.«transfers».arr g.raw).all (fun r =>
    TaxKernel.K.«kind».str r == "inheritance" && TaxKernel.K.«relation».str r == "unrelated" &&
    (r.getObjValAs? Int "deTariffClass").toOption == some 3 &&
    TaxKernel.K.«acquisitionScope».str r == "ordinary16" &&
    TaxKernel.K.«noPriorAcquisitionsConfirmed».bool r false &&
    TaxKernel.K.«soleAcquirerConfirmed».bool r false &&
    (r.getObjValAs? Int "estateDebts").toOption == some 0 &&
    (r.getObjValAs? Int "specificBusinessDebt").toOption == some 0 &&
    (r.getObjValAs? Bool "businessOptionRelief").toOption == some false &&
    (r.getObjValAs? Bool "businessAllowancePreviouslyUsed").toOption == some false &&
    (r.getObjValAs? Int "cash").toOption.isSome &&
    TaxKernel.K.«cash».int r (-1) >= 0 && TaxKernel.K.«cash».int r 0 <= 1000000 &&
    (r.getObjValAs? Int "value").toOption.isSome &&
    (TaxKernel.K.«deEstateAssets».arr r).size == 1 &&
    (TaxKernel.K.«deEstateAssets».arr r).all (fun a =>
      TaxKernel.K.«eligibleBusiness».bool a false &&
      (a.getObjValAs? Int "value").toOption.isSome &&
      TaxKernel.K.«value».int a (-1) >= 0 && TaxKernel.K.«value».int a 0 <= 1000000 &&
      TaxKernel.K.«value».int a 0 % 2000 == 0 &&
      (a.getObjValAs? Int "disposalYear").toOption == some 0 &&
      (a.getObjValAs? Int "excessWithdrawals").toOption == some 0 &&
      (a.getObjValAs? Int "assessedPreDiscountPercent").toOption == some 0 &&
      TaxKernel.K.«value».int r (-1) == TaxKernel.K.«value».int a 0 + TaxKernel.K.«cash».int r 0))

def enabled (g : CanonGlobal) : Bool :=
  enabledClassIII2026 g || enabled2026 g || (g.year == 2025 && TaxKernel.K.«deEstateFacts».bool g.raw false &&
  (TaxKernel.K.«deEstateLawYear».int g.raw 2025 == 2020 || TaxKernel.K.«deEstateLawYear».int g.raw 2025 == 2025) &&
  g.transfers.all (fun t =>
    t.prior.isEmpty && (t.kind == .inheritance || (t.kind == .gift && t.relation == .child))) &&
  (TaxKernel.K.«transfers».arr g.raw).all (fun r =>
    (if TaxKernel.K.«kind».str r == "gift" then TaxKernel.K.«deTariffClass».int r 3 == 1
     else (TaxKernel.K.«deTariffClass».int r 3 == 3 || (TaxKernel.K.«deTariffClass».int r 3 == 1 && TaxKernel.K.«relation».str r == "child" && TaxKernel.K.«acquisitionScope».str r == "ordinary16"))) && TaxKernel.K.«estateDebts».int r 0 == 0 &&
    TaxKernel.K.«specificBusinessDebt».int r 0 >= 0 &&
    TaxKernel.K.«specificBusinessDebt».int r 0 <= isum (((TaxKernel.K.«deEstateAssets».arr r).toList).map (fun a => pos (TaxKernel.K.«value».int a))) &&
    (TaxKernel.K.«specificBusinessDebt».int r 0 == 0 ||
      (TaxKernel.K.«deEstateAssets».arr r).all (fun a => TaxKernel.K.«assetType».str a == "companySharePart" && TaxKernel.K.«disposalYear».int a 0 == 0 && TaxKernel.K.«excessWithdrawals».int a 0 == 0)) &&
    !(TaxKernel.K.«businessOptionRelief».bool r false) &&
    (TaxKernel.K.«deEstateAssets».arr r).all (fun a =>
      TaxKernel.K.«excessWithdrawals».int a 0 >= 0 &&
      TaxKernel.K.«excessWithdrawals».int a 0 <= pos (TaxKernel.K.«value».int a) &&
      !(TaxKernel.K.«disposalYear».int a 0 != 0 && TaxKernel.K.«excessWithdrawals».int a 0 != 0)) &&
    isum ((((TaxKernel.K.«deEstateAssets».arr r).toList).filter (fun a => TaxKernel.K.«eligibleBusiness».bool a false)).map
      (fun a => pos (TaxKernel.K.«value».int a))) <= 26000000))

def assets (r : Json) : List Json := (TaxKernel.K.«deEstateAssets».arr r).toList

def assetValue (a : Json) : Int := pos (TaxKernel.K.«value».int a)

def qualified (a : Json) : Bool :=
  TaxKernel.K.«eligibleBusiness».bool a false && TaxKernel.K.«disposalYear».int a 0 == 0

def eligibleResidual (a : Json) : Int :=
  let v := assetValue a - pos (TaxKernel.K.«excessWithdrawals».int a)
  let saleYear := TaxKernel.K.«disposalYear».int a 0
  let yearsRetained := if saleYear == 0 then 5 else clamp 0 5 (saleYear - 1)
  v - divR .down (v * 85 * yearsRetained) 500

def residual (a : Json) : Int :=
  if !TaxKernel.K.«eligibleBusiness».bool a false then assetValue a else
    pos (TaxKernel.K.«excessWithdrawals».int a) + eligibleResidual a

def remainingEligible (r : Json) : Int :=
  isum ((assets r).filter qualified |>.map eligibleResidual)

def businessAllowance (r : Json) : Int :=
  if TaxKernel.K.«businessAllowancePreviouslyUsed».bool r false then 0 else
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
  let eligible := isum ((assets r).filter (fun a => TaxKernel.K.«eligibleBusiness».bool a false) |>.map assetValue)
  if value == 0 then 0 else divR .down
    (pos (TaxKernel.K.«specificBusinessDebt».int r) * (value - eligible + eligibleTaxable r)) value

def netAcquisition (r : Json) : Int :=
  pos (businessTaxable r + pos (TaxKernel.K.«cash».int r) - pos (TaxKernel.K.«estateDebts».int r) - deductibleBusinessDebt r)

def taxable (g : CanonGlobal) (r : Json) : Int :=
  let gift := TaxKernel.K.«kind».str r == "gift"
  let costs := if gift then 0 else if TaxKernel.K.«deEstateLawYear».int g.raw 2025 == 2020 then 10300 else 15000
  let allowance := if gift || TaxKernel.K.«deTariffClass».int r 3 == 1 then 400000 else 20000
  toMultiple .down 100 (pos (netAcquisition r - costs - allowance))

/-- Keep the §19a(3) asset ratio exact. Whole-EUR output floors the final
amount, equivalently rounding the rational credit upwards. -/
def credit (g : CanonGlobal) (r : Json) : Int :=
  let cl := TaxKernel.K.«deTariffClass».int r 3
  let ti := taxable g r
  let full := AssessedEstate.tax cl ti
  if cl == 1 || netAcquisition r == 0 then 0 else
    min full (divR .up ((full - AssessedEstate.tax 1 ti) * eligibleTaxable r) (netAcquisition r))

def charges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t,k) =>
    let r := (TaxKernel.K.«transfers».arr g.raw).getD k Json.null
    let fullValue := isum ((assets r).map assetValue) + pos (TaxKernel.K.«cash».int r)
    charge .estate (if t.kind == .gift then "Schenkungsteuer" else "Erbschaftsteuer")
      fullValue (fun _ => taxable g r) (AssessedEstate.tax (TaxKernel.K.«deTariffClass».int r 3))
      (credit := credit g r)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {k+1}")
      (statute := if g.year == 2026 && TaxKernel.K.«deTariffClass».int r 3 == 3 then
        "ErbStG §§2(1) Nr.1,10(1),(5) Nr.3,13a(1)-(9),13b,15(1),16(1) Nr.7,19(1),(3),19a(3),(4),37; legal year 2026; certified sole unrelated natural-person initial inheritance, one eligible business up to EUR1 million plus ordinary cash; no taxable business residual or preferential credit, debts, prior acquisitions, existing compliance breach or other relief; future compliance separate"
        else if g.year == 2026 then
        "ErbStG §§2(1) Nr.1,10(1),(5) Nr.3,13a(1)-(9),13b,15(1),16(1) Nr.2,17(2),19(1),(3),37; legal year 2026; certified sole adult-child initial assessment, one eligible business plus ordinary cash; no debts, prior acquisitions, existing compliance breach or other relief; future compliance separate"
        else if t.kind == .gift then
        s!"ErbStG §§10(1),13a(1),(2),(6) Nr.3,16(1) Nr.2,19; legal year {TaxKernel.K.«deEstateLawYear».int g.raw 2025}; eligible-business value and qualified excess withdrawals stated"
        else if TaxKernel.K.«deTariffClass».int r 3 == 1 then
          s!"ErbStG §§10(1),(5) Nr.3,(6) (2020),13a(1),(2),16(1) Nr.2,19; legal year {TaxKernel.K.«deEstateLawYear».int g.raw 2025}; eligible/noneligible company values and associated business debt stated; ordinary §16 assessment before §17 support and foreign credits"
        else s!"ErbStG §§10(1),(5) Nr.3,13a(1),(2),(6),16(1) Nr.7,19,19a(1)-(5); legal year {TaxKernel.K.«deEstateLawYear».int g.raw 2025}; eligible-business values, disposal year and cash stated; exact asset ratio, final whole-EUR floor")
end DeGlobal.EstateFacts
