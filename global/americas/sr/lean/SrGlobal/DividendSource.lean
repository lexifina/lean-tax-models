import TaxKernel.Global2
import SrTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SrGlobal.DividendSource
open TaxKernel TaxKernel.Global Lean

def boolFact (facts : Json) (key : String) (expected : Bool) : Bool :=
  match facts.getObjVal? key with
  | .error _ => true
  | .ok value => value.getBool?.toOption == some expected

def linkedBond (facts : Json) : Bool :=
  TaxKernel.K.«instrument».str facts == "bond" &&
    ["issuerProfit", "profitDistributions"].contains (TaxKernel.K.«distributionBasis».str facts)

def bondStatute : String := "Wet Dividendbelasting 1973 arts. 1(1)-(2), 3(1)(f), 5(1), 6: rente van obligaties waarop tevens uitdelingen kunnen geschieden; 25 percent van de opbrengst. Domestic source withholding, not annual income tax."

def cashBond (facts : Json) (foreign : Bool) : Bool :=
  let deemed := TaxKernel.K.«issuerIncorporatedIn».str facts == "SR"
  let incorporationKnown := (facts.getObjVal? TaxKernel.K.«issuerIncorporatedIn».name).isOk
  let resident := (facts.getObjValD TaxKernel.K.«payerResident».name).getBool?.toOption == some true
  let amount := (facts.getObjValD TaxKernel.K.«amount».name).getInt?.toOption
  let gross := match facts.getObjVal? TaxKernel.K.«amountBasis».name with
    | .error _ => true | .ok value => value.getStr?.toOption == some "gross"
  let deducted := match facts.getObjVal? TaxKernel.K.«withheld».name with
    | .error _ => true | .ok value => value.getInt?.toOption == some 0
  ["NV", "shareCapitalPartnership", "otherShareCapitalCompany"].contains (TaxKernel.K.«issuerLegalForm».str facts) &&
    !foreign && boolFact facts "foreign" false && (deemed || (boolFact facts "payerResident" true && (!incorporationKnown || resident))) &&
    ((facts.getObjVal? TaxKernel.K.«sourceCountry».name).isOk == false || TaxKernel.K.«sourceCountry».str facts == "SR") &&
    (amount.getD 0 > 0) && gross && deducted && boolFact facts "madeAvailable" true &&
    boolFact facts "paidInKind" false && boolFact facts "issuerBearsTax" false &&
    boolFact facts "netOfTax" false && boolFact facts "treatyRelief" false &&
    boolFact facts "withholdingExemption" false && boolFact facts "exempt" false && !(facts.getObjVal? TaxKernel.K.«treatyRateBp».name).isOk

def bondCharges (input : CanonGlobal) : List Charge :=
  if input.entity != .household then [] else
  let records := (TaxKernel.K.«incomes».arr input.raw).toList
  input.incomes.zipIdx.filterMap fun (item, index) =>
    let facts := records.getD index Json.null
    let owner := match facts.getObjVal? TaxKernel.K.«person».name with
      | .error _ => some 0 | .ok value => value.getNat?.toOption
    if item.kind == .interest && linkedBond facts && cashBond facts item.foreign &&
        owner.any (fun person => person < input.household.adults.length) then
      some (charge .pit "Dividendbelasting (winstdelende obligatie)" item.amount id
        (fun base => divR .down (25 * base) 100) (event := s!"income {index + 1} (interest)") (statute := bondStatute))
    else none

def capitalNotes (input : CanonGlobal) : List String :=
  let household := input.household
  let records := (TaxKernel.K.«incomes».arr input.raw).toList
  let isCapital := fun (item : Income) => item.amount != 0 && [.interest, .dividend, .rent].contains item.kind
  let annual := input.entity == .household && (household.interest != 0 || household.rentalIncome != 0 ||
    household.capitalGains != 0 || household.dividends != 0 || input.incomes.any isCapital ||
    input.disposals.any (fun item => item.proceeds != 0 || item.cost != 0))
  let bond := if input.entity == .company then
    ((TaxKernel.K.«paymentsAbroad».arr (input.raw.getObjValD TaxKernel.K.«company».name)).toList.any fun facts =>
      TaxKernel.K.«kind».str facts == "interest" && TaxKernel.K.«amount».int facts != 0 && linkedBond facts)
    else records.any fun facts => TaxKernel.K.«kind».str facts == "interest" && TaxKernel.K.«amount».int facts != 0 && linkedBond facts
  (if annual then ["Annual personal assessment of interest, dividends, rents and share gains is not computed. Ownership, net income, the combined non-wage assessment test and prior withholding matter (Inkomstenbelasting 1922 arts. 4-7, 9-10, 13, 31, 34, 52d-52g). Source withholding is separate."] else []) ++
  (if bond then ["For profit-participating bond interest, only gross cash made available from a qualifying SR share-capital issuer is priced; unsettled source, relief, prior withholding, valuation and issuer-borne tax are not computed (Wet Dividendbelasting 1973 arts. 1-6)."] else [])

def ordinaryGross (facts : Json) : Bool :=
  let gross := match facts.getObjVal? TaxKernel.K.«amountBasis».name with
    | .error _ => true | .ok value => value.getStr?.toOption == some "gross"
  gross && boolFact facts "issuerBearsTax" false && boolFact facts "netOfTax" false

def basisNotes (input : CanonGlobal) : List String :=
  let company := input.entity == .company
  let rows := if company then TaxKernel.K.«paymentsAbroad».arr (input.raw.getObjValD TaxKernel.K.«company».name) else TaxKernel.K.«incomes».arr input.raw
  let message := "Dividend withholding not computed: a net, issuer-borne or unclear amount is not ordinary gross proceeds. Wet Dividendbelasting 1973 arts. 5(1)-(2), 6: when the issuer bears the tax, the proceeds are multiplied by 100/75 before applying 25 percent. A net amount alone does not establish who bore the tax."
  let events := rows.toList.zipIdx.filterMap fun (facts, index) =>
    if TaxKernel.K.«kind».str facts == "dividend" && TaxKernel.K.«amount».int facts > 0 && !ordinaryGross facts then
      some (s!"{if company then "payment" else "income"} {index + 1} (dividend): " ++ message)
    else none
  if !company && input.household.dividends > 0 && !ordinaryGross ((input.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«dividends».name)
    then ("household dividends: " ++ message) :: events else events

def domesticAmount (g : CanonGlobal) : Int :=
  let aggregateFacts := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«dividends».name
  let aggregate := if TaxKernel.K.«payerResident».bool aggregateFacts true && ordinaryGross aggregateFacts then g.household.dividends else 0
  let records := (TaxKernel.K.«incomes».arr g.raw).toList
  aggregate + isum (g.incomes.zipIdx.map fun (item, index) =>
    let facts := records.getD index Json.null
    if item.kind == .dividend && !item.foreign && TaxKernel.K.«payerResident».bool facts true && ordinaryGross facts
    then item.amount else 0)


/-! Resident annual settlement, 2025 and 2026. Official source, year checks and
conditions: owners/SR/RESIDENT_SETTLEMENT.md. The collection lines remain; this
charge credits them against the assessment under IB 1922 arts. 52d-52f. -/

def fullYearResident (facts : Json) : Bool :=
  ["resident", "taxResident"].all (fun key => boolFact facts key true) &&
  (!(facts.getObjVal? TaxKernel.K.«residentMonths».name).isOk ||
    (facts.getObjValD TaxKernel.K.«residentMonths».name).getInt?.toOption == some 12) &&
  (!(facts.getObjVal? TaxKernel.K.«residenceCountry».name).isOk || TaxKernel.K.«residenceCountry».str facts == "SR") &&
  ["taxExempt", "consularExemption", "specialAssessment", "multipleEmployers",
    "spouseBusinessEmployment"].all (fun key => boolFact facts key false)

/-- IB 1922 arts. 4(3), 7(1)(c), 9(d): 'Hieronder worden niet verstaan voordelen behaald met de
aan- en verkoop van vermogensbestanddelen waaraan, tussen de tijdstippen van aan- en verkoop,
geen veranderingen zijn aangebracht'; 'winst, ontstaan enkel door speculatie in fondsen of
goederen anders dan in de uitoefening van een bedrijf'. Ordinary household capital gains do not
enter the annual base unless flagged as business or altered-asset gains (2025 & 2026). -/
def privateUnchangedGains (g : CanonGlobal) : Bool :=
  g.household.capitalGains == 0 ||
  [g.raw, g.household.raw].all (fun facts =>
    boolFact facts "capitalGainsPrivateUnchanged" true &&
    ["capitalGainsBusiness", "capitalGainsAssetChanged"].all (fun key => boolFact facts key false))

def settlementInputsEligible (g : CanonGlobal) : Bool :=
  let h := g.household
  let capital := h.interest != 0 || h.dividends != 0 || h.rentalIncome != 0 ||
    g.incomes.any (fun item => item.amount != 0 && [.interest, .dividend, .rent].contains item.kind)
  let ordinary := fun facts => ordinaryGross facts &&
    boolFact facts "payerResident" true &&
    (!(facts.getObjVal? TaxKernel.K.«sourceCountry».name).isOk || TaxKernel.K.«sourceCountry».str facts == "SR") &&
    ["foreign", "exempt", "treatyRelief"].all (fun key => boolFact facts key false) &&
    ["costs", "expenses", "withheld"].all (fun key => intField facts key == 0) &&
    TaxKernel.K.«instrument».str facts == ""
  g.entity == .household && capital && !h.adults.isEmpty && h.adults.length <= 2 &&
  fullYearResident g.raw && fullYearResident h.raw &&
  -- IB 1922 arts. 4(3), 52d-52f: positive and negative net business income enter the resident assessment.
  h.adults.all (fun adult => adult.pension >= 0) && -- IB 1922 arts. 4(3), 7(9), 8(1), 34(1): ordinary positive pensions enter annual net income.
  (TaxKernel.K.«adults».arr h.raw).toList.all (fun facts => fullYearResident facts &&
    ["taxFreeReimbursement", "mortgageInterest", "lossesForward", "deductions",
      "pensionContributions", "charitable"].all (fun key => intField facts key == 0)) &&
  h.charitable == 0 && h.pensionContributions == 0 && privateUnchangedGains g && -- IB art. 7(1)(c).
  g.disposals.isEmpty &&
  ["interest", "dividends", "rentalIncome"].all (fun key =>
    ordinary ((g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD key) &&
    boolFact ((g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD key) "payerResident" true) &&
  g.incomes.zipIdx.all (fun (item, index) =>
    [.interest, .dividend, .rent, .selfEmployment].contains item.kind &&
    item.person < h.adults.length && !item.foreign && item.withheld == 0 &&
    -- IB 1922 art. 4(3): ordinary net business income is included with either sign.
    ordinary ((TaxKernel.K.«incomes».arr g.raw)[index]?.getD .null)) &&
  h.dividends >= 0 && g.incomes.all (fun item => item.kind != .dividend || item.amount >= 0)

/-- Unattributed household aggregates follow the canonical equal-share convention;
indexed income records keep their actual recipient. Signed amounts sum exactly. -/
def aggregateFor (g : CanonGlobal) (amount : Int) (index : Nat) : Int :=
  if g.household.adults.length == 1 then amount
  else if index == 0 then amount / 2 else amount - amount / 2

def otherFor (g : CanonGlobal) (index : Nat) : Int :=
  aggregateFor g (g.household.interest + g.household.dividends + g.household.rentalIncome) index +
  isum ((g.incomes.filter (fun item => item.person == index)).map (·.amount)) +
  (g.household.adults[index]?.map (·.selfEmployment)).getD 0

/-- IB 1922 arts. 4(3), 7(9), 8(1), 34(1), 52d-52f: ordinary resident pensions enter
annual net income alongside wages (net of art. 18(3) wage costs) and net capital/business
income; special, foreign, lump-sum or non-ordinary pensions remain outside this path (2025 & 2026). -/
def ordinaryPensionEligible (g : CanonGlobal) (index : Nat) : Bool :=
  let facts := (TaxKernel.K.«adults».arr g.household.raw)[index]?.getD .null
  boolFact facts "pensionOrdinary" true &&
  ["pensionForeign", "pensionLumpSum", "pensionRefund", "pensionSpecialAssessment"].all
    (fun key => boolFact facts key false)

def settlementEligible (g : CanonGlobal) : Bool :=
  settlementInputsEligible g &&
  g.household.adults.zipIdx.all (fun (adult, index) =>
    adult.pension == 0 || ordinaryPensionEligible g index)

def domesticFor (g : CanonGlobal) (index : Nat) : Int :=
  aggregateFor g g.household.dividends index +
  isum ((g.incomes.filter (fun item => item.person == index && item.kind == .dividend)).map (·.amount))

def withholdingFor (g : CanonGlobal) (index : Nat) : Int :=
  let whole := divR .down (25 * domesticAmount g) 100
  if g.household.adults.length == 1 then whole
  else
    let first := divR .down (25 * domesticFor g 0) 100
    if index == 0 then first else whole - first

def settlementCharges (g : CanonGlobal) : List Charge :=
  if !settlementEligible g then [] else
  g.household.adults.zipIdx.filterMap fun (adult, index) =>
    let other := otherFor g index
    -- Art. 52f tests the entire non-wage amount, not only its excess.
    if other <= 7500 then none else
    let wage := pos adult.wages
    let pension := pos adult.pension
    let net := pos (wage - SrTax.costs wage + pension + other)
    let pensionNote := if pension == 0 then "" else
      " IB 1922 arts. 4(3), 7(9), 8(1), 34(1): ordinary taxable pension enters annual net income as supplied (consistent with SrTax.person); AOV/art. 8(2) statutory exemptions are not separately subtracted from this input field."
    let advance := (SrTax.person adult).tax + withholdingFor g index
    some (charge .pit "Inkomstenbelasting jaarlijkse verrekening" net id
      (fun base => SrTax.sched.tax Rule.unitDown base) (credit := advance) (refundable := true)
      (event := s!"resident assessment {index + 1}")
      (statute := "Inkomstenbelasting 1922 arts. 4(1)-(3), 6(1), 7(1), 8(1), 10, 13, 18(3), 31(1), 34(1), 52d-52f: 'positieve en negatieve zuivere opbrengst'; 'SRD 108.000' nihil; 8/18/28/38 percent; 'niet meer dan SRD 7.500'; 'in mindering gebracht dan wel, voor zover nodig, verrekend; indien verrekening niet mogelijk is vindt teruggave plaats'. 2025/2026 ordinary resident assessment; collection amounts credited; wage costs apply to wages." ++ pensionNote))

def settlementNotes (g : CanonGlobal) : List String :=
  if !settlementEligible g then [] else
  ["Resident annual income tax: ordinary net capital/business amounts and ordinary taxable pensions are attributed per taxpayer; collection lines remain and annual assessments credit them, including refunds (IB 1922 arts. 4, 6, 8, 34, 52d-52f). At or below the combined SRD 7,500 non-wage cutoff, no assessment or credit is made. Ordinary private capital gains on assets unchanged between purchase and sale do not enter the income base unless flagged as business or altered-asset gains (IB arts. 7(1)(c), 9(d)). Foreign, lump-sum, refund or special-assessment pensions remain excluded when flagged. The legacy PIT field remains the payroll projection."] ++
  (if g.household.adults.length == 2 &&
    (g.household.interest != 0 || g.household.dividends != 0 || g.household.rentalIncome != 0)
   then ["Unattributed two-adult household capital aggregates use equal ownership as the canonical convention; this is not a statutory marital split. Use incomes[].person for actual recipient attribution."] else [])

def assessmentNotes (g : CanonGlobal) : List String :=
  if !g.companyOnly && (g.household.dividends > 0 || g.incomes.any fun item => item.kind == .dividend && item.amount > 0)
  then ["Dividendbelasting is domestic source withholding (Wet Dividendbelasting 1973 arts. 1, 5, 6); unmarked dividends are treated as domestic. The resident annual assessment, withholding credits and any refund are not computed for dividends (Inkomstenbelasting 1922 arts. 4, 6, 52d-52g)."]
  else []

def withNotes (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args input =>
      let prior := model.unsupported args input ++ assessmentNotes input ++ capitalNotes input ++ basisNotes input
      let kept := if settlementEligible input then prior.filter (fun note =>
        !(note.startsWith "Annual personal assessment of" || note.startsWith "Dividendbelasting is domestic source withholding")) else prior
      kept ++ settlementNotes input }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withNotes model.base, years := model.years.map withNotes }

end SrGlobal.DividendSource
