import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Qualified domestic corporate dividend withholding, 2025 and 2026

ET242-1/Law2277/2022art12: "tarifa del diez por ciento (10%) a título de
retención ... trasladable e imputable". Current Decree1625/2016 art1.2.4.7.9,
as amended Decree1103/2023art5, requires profits generated from2017, not
decreed payable by31December2022, distributed from1January2023. Both rule years.
Original official words, URLs, versions, hashes and all conditions:
owners/CO/FIXES.md candidate14, SOURCES.json, current_d1625_1.2.4.7.9_review.txt.

company.coDomesticDividendFirstReceiptNonTaxableConfirmed affirms ONE actual
current-year domestic ordinary corporate payment/credit to the FIRST national
company recipient, issuer-qualified ET48/49(3) non-taxable profits in that
production/payability profile. No noncontributor, special-regime, CHC, duly
registered group/control, SIMPLE, stable megainvestment or Andean-origin
exception applies; no redistribution with prior transferable withholding.
The actual gross payment is coDomesticDividendFirstReceiptNonTaxableGross,
included in company.dividendsPaid and not in company.paymentsAbroad. These
separate inputs do not change the meaning of canonical nonresident payments.

Withholding liability only; recipient ordinary income and final-beneficiary
transferable credit/certificate, taxable profits, historic entitlement,
exceptions, multiple domestic payments and tax-payment/declaration precision
require other facts. Whole-COP DOWN convention retained. No minimum holding
percentage or blanket partial exemption is inferred. Missing/false confirmation
is neutral; omitted/null gross means zero only under complete confirmation.
-/
namespace CoGlobal.DomesticDividendWithholding
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name

def amountField (j : Json) (key : String) : Option Int :=
  match j.getObjVal? key with
  | .error _ => some 0
  | .ok Json.null => some 0
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % denominator == 0
    then some (n.mantissa / denominator) else none
  | _ => none

def selected (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
    TaxKernel.K.«coDomesticDividendFirstReceiptNonTaxableConfirmed».bool (companyJ g)

def gross (g : CanonGlobal) : Int :=
  (amountField (companyJ g) "coDomesticDividendFirstReceiptNonTaxableGross").getD 0

def simpleInput (g : CanonGlobal) : Bool :=
  ["businessPeriods", "businessStartedOn", "businessInterests"].any
    (fun key => match (companyJ g).getObjVal? key with
      | .error _ => false
      | .ok Json.null => false
      | _ => true)

def qualified (g : CanonGlobal) : Bool :=
  selected g && g.entity == .company && !simpleInput g &&
    (amountField (companyJ g) "coDomesticDividendFirstReceiptNonTaxableGross").isSome &&
    (amountField (companyJ g) "dividendsPaid").isSome &&
    gross g <= (amountField (companyJ g) "dividendsPaid").getD 0 &&
    gross g <= g.company.dividendsPaid

def family : Family :=
  { name := "1200 qualified domestic first-recipient dividend withholding", covers := [.cit],
    run := fun _ g _ =>
      if !qualified g || gross g == 0 then [] else
      [charge .cit "Retención sobre dividendos a sociedad nacional" (gross g) id
        (fun base => divR .down (base * 1000) BP)
        (bearer := .withheld) (event := "domestic first-recipient dividend")
        (statute := "ET242-1/Law2277/2022art12:10%; current Decree1625/2016 art1.2.4.7.9/Decree1103/2023art5: qualified non-taxable profits generated2017onward, not payable by31Dec2022, current-year first domestic recipient. Full exclusions/payment qualification declared; transferable final-beneficiary credit not computed here. Official sources/conditions owners/CO/FIXES.md candidate14")] }

def notes (g : CanonGlobal) : List String :=
  if !selected g then [] else if !qualified g then
    ["1200 uncomputed: declared domestic first-recipient dividend requires a company, one fully qualified actual current-year non-taxable distribution, nonnegative integer gross included in dividendsPaid, no SIMPLE inputs and all production/payability/recipient/exclusion facts. Prior charges retained; statutory scope is not inferred."]
  else
    ["Domestic dividend withholding: one confirmed ET48/49(3) payment to first national corporate recipient; profits generated from2017 and not payable by31Dec2022. Ordinary parties, no applicable noncontributor/special/CHC/group/SIMPLE/megainvestment/Andean-origin exception. Gross is included in dividendsPaid and distinct from paymentsAbroad. Withholding only; final-beneficiary credit/certification and declaration/payment rounding require other facts."]

def wrap (m : GlobalModel) : GlobalModel :=
  if !(m.year == "2025" || m.year == "2026") then m else
  let families := m.families ++ [family]
  let unsupported := fun args g => m.unsupported args g ++ notes g
  { m with families, unsupported }

def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end CoGlobal.DomesticDividendWithholding
