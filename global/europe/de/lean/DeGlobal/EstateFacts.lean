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

def enabled (g : CanonGlobal) : Bool :=
  g.year == 2025 && boolField g.raw "deEstateFacts" false &&
  (intField g.raw "deEstateLawYear" 2025 == 2020 || intField g.raw "deEstateLawYear" 2025 == 2025) &&
  g.transfers.all (fun t =>
    t.prior.isEmpty && (t.kind == .inheritance || (t.kind == .gift && t.relation == .child))) &&
  (arrField g.raw "transfers").all (fun r =>
    (if strField r "kind" == "gift" then intField r "deTariffClass" 3 == 1
     else intField r "deTariffClass" 3 == 3) && intField r "estateDebts" 0 == 0 &&
    !(boolField r "businessOptionRelief" false) &&
    (arrField r "deEstateAssets").all (fun a =>
      intField a "excessWithdrawals" 0 >= 0 &&
      intField a "excessWithdrawals" 0 <= pos (intField a "value") &&
      !(intField a "disposalYear" 0 != 0 && intField a "excessWithdrawals" 0 != 0)) &&
    isum ((((arrField r "deEstateAssets").toList).filter (fun a => boolField a "eligibleBusiness" false)).map
      (fun a => pos (intField a "value"))) <= 26000000)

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

def netAcquisition (r : Json) : Int :=
  pos (businessTaxable r + pos (intField r "cash") - pos (intField r "estateDebts"))

def taxable (g : CanonGlobal) (r : Json) : Int :=
  let gift := strField r "kind" == "gift"
  let costs := if gift then 0 else if intField g.raw "deEstateLawYear" 2025 == 2020 then 10300 else 15000
  let allowance := if gift then 400000 else 20000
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
      (statute := if t.kind == .gift then
        s!"ErbStG §§10(1),13a(1),(2),(6) Nr.3,16(1) Nr.2,19; legal year {intField g.raw "deEstateLawYear" 2025}; eligible-business value and qualified excess withdrawals stated"
        else s!"ErbStG §§10(1),(5) Nr.3,13a(1),(2),(6),16(1) Nr.7,19,19a(1)-(5); legal year {intField g.raw "deEstateLawYear" 2025}; eligible-business values, disposal year and cash stated; exact asset ratio, final whole-EUR floor")
end DeGlobal.EstateFacts
