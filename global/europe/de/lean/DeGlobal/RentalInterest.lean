import TaxKernel.Global2

/-!
# Interest economically connected with rental property, Germany 2025 and 2026

EStG §9(1) sentences 1-2: "Werbungskosten sind Aufwendungen zur Erwerbung,
Sicherung und Erhaltung der Einnahmen. Sie sind bei der Einkunftsart abzuziehen,
bei der sie erwachsen sind." Sentence 3 no.1 includes "Schuldzinsen ... soweit
sie mit einer Einkunftsart in wirtschaftlichem Zusammenhang stehen".
EStG §21(1) no.1 covers income from rented immovable property.
Annual official BMF LStH 2025/2026 pages, original words, URLs and hashes:
jobs/owndeb/X-386db7df-law.json.

`household.investmentLoanInterestSource = "rentalProperty"` classifies the
interest as an expense economically connected with the rental income, instead
of the existing capital-investment expense governed by EStG §20(9).
`rentalIncome` then supplies rental income BEFORE this particular interest
expense; `investmentLoanInterest` supplies its deductible property-related
amount, after any private-use allocation or subsidy restriction. Do not also
subtract that expense in rentalIncome. Ordinary rent less equal qualifying
interest gives zero income; excess deductible interest can give a loss.
The connection, allocation and any loss restriction are supplied assessment
facts; this adapter does not determine them or the timing of a loan discount.
An absent or different source preserves the existing capital-expense treatment.
-/
namespace DeGlobal.RentalInterest
open Lean TaxKernel TaxKernel.Global

def wholeInt (j : Json) (key : String) : Option Int :=
  match j.getObjVal? key with
  | .ok (.num n) =>
    let x := numToInt n
    if n.mantissa == x * ((10 : Int) ^ n.exponent) then some x else none
  | _ => none

def errorLine (j : Json) (message : String) : String :=
  (Json.mkObj [("id", j.getObjValD "id"), ("error", toJson message)]).compress

def line (run : String → String) (text : String) : String :=
  match Json.parse text with
  | .error _ => run text
  | .ok j =>
    let h := j.getObjValD "household"
    let year := natField j "year" (natField h "year" 2025)
    if strField j "entity" "household" != "household" || !(year == 2025 || year == 2026) ||
        strField h "investmentLoanInterestSource" "" != "rentalProperty" then run text else
    match wholeInt h "rentalIncome", wholeInt h "investmentLoanInterest" with
    | some beforeInterest, some interest =>
      if interest < 0 then errorLine j "Rental-property interest expense must be nonnegative" else
      -- EStG §9(1) S.2, S.3 Nr.1: deduct at the income source with the economic connection.
      let net := beforeInterest - interest
      let prepared := j.setObjVal! "household"
        ((h.setObjVal! "rentalIncome" (toJson net)).setObjVal! "investmentLoanInterest" (toJson (0 : Int)))
      let out := run prepared.compress
      match Json.parse out with
      | .error _ => out
      | .ok result =>
        (result.setObjVal! "deRentalIncomeComputation" (Json.mkObj [
          ("beforeInterest", toJson beforeInterest), ("interest", toJson interest),
          ("net", toJson net), ("statute", toJson "EStG §9(1) S.2, S.3 Nr.1; §21(1) Nr.1")])).compress
    | _, _ => errorLine j "Rental-property classification requires whole-euro rentalIncome before this expense and investmentLoanInterest"
end DeGlobal.RentalInterest
