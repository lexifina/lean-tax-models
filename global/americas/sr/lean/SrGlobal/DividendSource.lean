import TaxKernel.Global2

namespace SrGlobal.DividendSource
open TaxKernel TaxKernel.Global Lean

def boolFact (facts : Json) (key : String) (expected : Bool) : Bool :=
  match facts.getObjVal? key with
  | .error _ => true
  | .ok value => value.getBool?.toOption == some expected

def linkedBond (facts : Json) : Bool :=
  strField facts "instrument" == "bond" &&
    ["issuerProfit", "profitDistributions"].contains (strField facts "distributionBasis")

def bondStatute : String := "Wet Dividendbelasting 1973 arts. 1(1)-(2), 3(1)(f), 5(1), 6: rente van obligaties waarop tevens uitdelingen kunnen geschieden; 25 percent van de opbrengst. Domestic source withholding, not annual income tax."

def cashBond (facts : Json) (foreign : Bool) : Bool :=
  let deemed := strField facts "issuerIncorporatedIn" == "SR"
  let incorporationKnown := (facts.getObjVal? "issuerIncorporatedIn").isOk
  let resident := (facts.getObjValD "payerResident").getBool?.toOption == some true
  let amount := (facts.getObjValD "amount").getInt?.toOption
  let gross := match facts.getObjVal? "amountBasis" with
    | .error _ => true | .ok value => value.getStr?.toOption == some "gross"
  let deducted := match facts.getObjVal? "withheld" with
    | .error _ => true | .ok value => value.getInt?.toOption == some 0
  ["NV", "shareCapitalPartnership", "otherShareCapitalCompany"].contains (strField facts "issuerLegalForm") &&
    !foreign && boolFact facts "foreign" false && (deemed || (boolFact facts "payerResident" true && (!incorporationKnown || resident))) &&
    ((facts.getObjVal? "sourceCountry").isOk == false || strField facts "sourceCountry" == "SR") &&
    (amount.getD 0 > 0) && gross && deducted && boolFact facts "madeAvailable" true &&
    boolFact facts "paidInKind" false && boolFact facts "issuerBearsTax" false &&
    boolFact facts "netOfTax" false && boolFact facts "treatyRelief" false &&
    boolFact facts "withholdingExemption" false && boolFact facts "exempt" false && !(facts.getObjVal? "treatyRateBp").isOk

def bondCharges (input : CanonGlobal) : List Charge :=
  if input.entity != .household then [] else
  let records := (arrField input.raw "incomes").toList
  input.incomes.zipIdx.filterMap fun (item, index) =>
    let facts := records.getD index Json.null
    let owner := match facts.getObjVal? "person" with
      | .error _ => some 0 | .ok value => value.getNat?.toOption
    if item.kind == .interest && linkedBond facts && cashBond facts item.foreign &&
        owner.any (fun person => person < input.household.adults.length) then
      some (charge .pit "Dividendbelasting (winstdelende obligatie)" item.amount id
        (fun base => divR .down (25 * base) 100) (event := s!"income {index + 1} (interest)") (statute := bondStatute))
    else none

def capitalNotes (input : CanonGlobal) : List String :=
  let household := input.household
  let records := (arrField input.raw "incomes").toList
  let isCapital := fun (item : Income) => item.amount != 0 && [.interest, .dividend, .rent].contains item.kind
  let annual := input.entity == .household && (household.interest != 0 || household.rentalIncome != 0 ||
    household.capitalGains != 0 || household.dividends != 0 || input.incomes.any isCapital ||
    input.disposals.any (fun item => item.proceeds != 0 || item.cost != 0))
  let bond := if input.entity == .company then
    ((arrField (input.raw.getObjValD "company") "paymentsAbroad").toList.any fun facts =>
      strField facts "kind" == "interest" && intField facts "amount" != 0 && linkedBond facts)
    else records.any fun facts => strField facts "kind" == "interest" && intField facts "amount" != 0 && linkedBond facts
  (if annual then ["Annual personal assessment of interest, dividends, rents and share gains is not computed. Ownership, net income, the combined non-wage assessment test and prior withholding matter (Inkomstenbelasting 1922 arts. 4-7, 9-10, 13, 31, 34, 52d-52g). Source withholding is separate."] else []) ++
  (if bond then ["For profit-participating bond interest, only gross cash made available from a qualifying SR share-capital issuer is priced; unsettled source, relief, prior withholding, valuation and issuer-borne tax are not computed (Wet Dividendbelasting 1973 arts. 1-6)."] else [])

def ordinaryGross (facts : Json) : Bool :=
  let gross := match facts.getObjVal? "amountBasis" with
    | .error _ => true | .ok value => value.getStr?.toOption == some "gross"
  gross && boolFact facts "issuerBearsTax" false && boolFact facts "netOfTax" false

def basisNotes (input : CanonGlobal) : List String :=
  let company := input.entity == .company
  let rows := if company then arrField (input.raw.getObjValD "company") "paymentsAbroad" else arrField input.raw "incomes"
  let message := "Dividend withholding not computed: a net, issuer-borne or unclear amount is not ordinary gross proceeds. Wet Dividendbelasting 1973 arts. 5(1)-(2), 6: when the issuer bears the tax, the proceeds are multiplied by 100/75 before applying 25 percent. A net amount alone does not establish who bore the tax."
  let events := rows.toList.zipIdx.filterMap fun (facts, index) =>
    if strField facts "kind" == "dividend" && intField facts "amount" > 0 && !ordinaryGross facts then
      some (s!"{if company then "payment" else "income"} {index + 1} (dividend): " ++ message)
    else none
  if !company && input.household.dividends > 0 && !ordinaryGross ((input.raw.getObjValD "incomePayers").getObjValD "dividends")
    then ("household dividends: " ++ message) :: events else events

def domesticAmount (g : CanonGlobal) : Int :=
  let aggregateFacts := (g.raw.getObjValD "incomePayers").getObjValD "dividends"
  let aggregate := if boolField aggregateFacts "payerResident" true && ordinaryGross aggregateFacts then g.household.dividends else 0
  let records := (arrField g.raw "incomes").toList
  aggregate + isum (g.incomes.zipIdx.map fun (item, index) =>
    let facts := records.getD index Json.null
    if item.kind == .dividend && !item.foreign && boolField facts "payerResident" true && ordinaryGross facts
    then item.amount else 0)

def assessmentNotes (g : CanonGlobal) : List String :=
  if !g.companyOnly && (g.household.dividends > 0 || g.incomes.any fun item => item.kind == .dividend && item.amount > 0)
  then ["Dividendbelasting is domestic source withholding (Wet Dividendbelasting 1973 arts. 1, 5, 6); unmarked dividends are treated as domestic. The resident annual assessment, withholding credits and any refund are not computed for dividends (Inkomstenbelasting 1922 arts. 4, 6, 52d-52g)."]
  else []

def withNotes (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args input => model.unsupported args input ++ assessmentNotes input ++ capitalNotes input ++ basisNotes input }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withNotes model.base, years := model.years.map withNotes }

end SrGlobal.DividendSource
