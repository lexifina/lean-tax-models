import TaxKernel.Global2
import SrTax.Basic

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


/-! Resident annual settlement, 2025 and 2026. Official source, year checks and
conditions: owners/SR/RESIDENT_SETTLEMENT.md. The collection lines remain; this
charge credits them against the assessment under IB 1922 arts. 52d-52f. -/

def fullYearResident (facts : Json) : Bool :=
  ["resident", "taxResident"].all (fun key => boolFact facts key true) &&
  (!(facts.getObjVal? "residentMonths").isOk ||
    (facts.getObjValD "residentMonths").getInt?.toOption == some 12) &&
  (!(facts.getObjVal? "residenceCountry").isOk || strField facts "residenceCountry" == "SR") &&
  ["taxExempt", "consularExemption", "specialAssessment", "multipleEmployers",
    "spouseBusinessEmployment"].all (fun key => boolFact facts key false)

/-- IB 1922 art. 7(1)(c): 'geen veranderingen zijn aangebracht' between purchase and sale.
The aggregate gain must be declared private and unchanged; business or altered assets
remain outside this settlement path. The same condition applies in 2025 and 2026. -/
def privateUnchangedGains (g : CanonGlobal) : Bool :=
  g.household.capitalGains == 0 ||
  ((boolField g.raw "capitalGainsPrivateUnchanged" false ||
    boolField g.household.raw "capitalGainsPrivateUnchanged" false) &&
   [g.raw, g.household.raw].all (fun facts =>
     boolFact facts "capitalGainsPrivateUnchanged" true &&
     ["capitalGainsBusiness", "capitalGainsAssetChanged"].all (fun key => boolFact facts key false)))

def settlementInputsEligible (g : CanonGlobal) : Bool :=
  let h := g.household
  let capital := h.interest != 0 || h.dividends != 0 || h.rentalIncome != 0 ||
    g.incomes.any (fun item => item.amount != 0 && [.interest, .dividend, .rent].contains item.kind)
  let ordinary := fun facts => ordinaryGross facts &&
    boolFact facts "payerResident" true &&
    (!(facts.getObjVal? "sourceCountry").isOk || strField facts "sourceCountry" == "SR") &&
    ["foreign", "exempt", "treatyRelief"].all (fun key => boolFact facts key false) &&
    ["costs", "expenses", "withheld"].all (fun key => intField facts key == 0) &&
    strField facts "instrument" == ""
  g.entity == .household && capital && !h.adults.isEmpty && h.adults.length <= 2 &&
  fullYearResident g.raw && fullYearResident h.raw &&
  -- IB 1922 arts. 4(3), 52d-52f: positive and negative net business income enter the resident assessment.
  h.adults.all (fun adult => adult.pension >= 0) && -- IB8/34: positive pensions require the nil-bound check below.
  (arrField h.raw "adults").toList.all (fun facts => fullYearResident facts &&
    ["taxFreeReimbursement", "mortgageInterest", "lossesForward", "deductions",
      "pensionContributions", "charitable"].all (fun key => intField facts key == 0)) &&
  h.charitable == 0 && h.pensionContributions == 0 && privateUnchangedGains g && -- IB art. 7(1)(c).
  g.disposals.isEmpty &&
  ["interest", "dividends", "rentalIncome"].all (fun key =>
    ordinary ((g.raw.getObjValD "incomePayers").getObjValD key) &&
    boolFact ((g.raw.getObjValD "incomePayers").getObjValD key) "payerResident" true) &&
  g.incomes.zipIdx.all (fun (item, index) =>
    [.interest, .dividend, .rent, .selfEmployment].contains item.kind &&
    item.person < h.adults.length && !item.foreign && item.withheld == 0 &&
    -- IB 1922 art. 4(3): ordinary net business income is included with either sign.
    ordinary ((arrField g.raw "incomes")[index]?.getD .null)) &&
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

/-- IB 1922 arts. 4(3), 8, 10: this input is the pension's net assessable amount
after applicable exemptions and related deductible costs. The no-wage condition keeps
unverified allocation of wage/pension costs outside this path. Gross amounts are not converted. -/
def netPensionDeclared (g : CanonGlobal) (index : Nat) : Bool :=
  strField ((arrField g.household.raw "adults")[index]?.getD .null) "pensionAmountBasis" == "netTaxable" &&
  (g.household.adults[index]?.map (fun adult => adult.wages == 0)).getD false

/-- IB 1922 arts. 4(3), 8(1)-(2), 34(1): ordinary receipts before wage costs or
pension exemptions bound taxable income above. No annual exemption amount is assumed. -/
def pensionUpper (g : CanonGlobal) (index : Nat) : Int :=
  let receipts := (g.household.adults[index]?.map
    (fun adult => pos adult.wages + pos adult.pension)).getD 0
  pos (receipts + otherFor g index)

/-- Art. 34(1): 'over het eerste gehele bedrag ... bedraagt de belasting nihil'.
Art. 52f: known non-wage income must already require an assessment. Ordinary pension
is accepted as an explicitly declared net amount with no wages, or when its full
stated amount leaves the income upper bound inside the statutory nil band. -/
def settlementEligible (g : CanonGlobal) : Bool :=
  settlementInputsEligible g &&
  g.household.adults.zipIdx.all (fun (adult, index) =>
    adult.pension == 0 ||
    (let facts := (arrField g.household.raw "adults")[index]?.getD .null
     boolField facts "pensionOrdinary" false && boolFact facts "pensionOrdinary" true &&
     ["pensionForeign", "pensionLumpSum", "pensionRefund", "pensionSpecialAssessment"].all
       (fun key => boolFact facts key false) &&
     -- IB52f: 'uitgezonderd loon, niet meer dan SRD 7.500'; the known other income exceeds that cutoff.
     -- IB34(1): 'over het eerste gehele bedrag van SRD 108.000.- ... bedraagt de belasting nihil'.
     -- Held fixed cutoff (SB2024no3); shared 2025/2026 rule, before any tax rounding.
     otherFor g index > 7500 &&
     (netPensionDeclared g index ||
      (pensionUpper g index <= 108000 && SrTax.sched.tax Rule.unitDown (pensionUpper g index) == 0))))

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
    -- IB4/8/10: a declared net pension amount is already after its exemptions and costs.
    let declaredNet := netPensionDeclared g index
    let taxablePension := if declaredNet then pos adult.pension else 0
    let net := if adult.pension == 0 || declaredNet
      then pos (wage - SrTax.costs wage + taxablePension + other) else pensionUpper g index
    let pensionBasisNote := if adult.pension == 0 then "" else if declaredNet then
      " IB 1922 arts. 4(3), 8, 10, 34: declared net taxable ordinary pension enters the assessment after its exemptions and deductible costs; this input component is not computed from gross pension. No-wage scope; gross pension qualification and annual exemption amounts remain uncomputed."
      else " IB 1922 arts. 8(1)-(2), 34(1): displayed base is an ordinary income upper bound before wage costs or pension exemptions; tax is nil even at that upper bound. Exact taxable pension and annual exempt amounts are not asserted."
    let advance := (SrTax.person adult).tax + withholdingFor g index
    some (charge .pit "Inkomstenbelasting jaarlijkse verrekening" net id
      (fun base => SrTax.sched.tax Rule.unitDown base) (credit := advance) (refundable := true)
      (event := s!"resident assessment {index + 1}")
      (statute := "Inkomstenbelasting 1922 arts. 4(1)-(3), 6(1), 7(1), 10, 13, 18(3), 31(1), 34(1), 52d-52f: 'positieve en negatieve zuivere opbrengst'; 'SRD 108.000' nihil; 8/18/28/38 percent; 'niet meer dan SRD 7.500'; 'in mindering gebracht dan wel, voor zover nodig, verrekend; indien verrekening niet mogelijk is vindt teruggave plaats'. 2025/2026 ordinary resident assessment; collection amounts credited; wage costs apply to wages; declared net pension already includes its related costs." ++ pensionBasisNote))

def settlementNotes (g : CanonGlobal) : List String :=
  if !settlementEligible g then [] else
  ["Resident annual income tax: ordinary net capital/business amounts are attributed per taxpayer; collection lines remain and annual assessments credit them, including refunds (IB 1922 arts. 4, 6, 34, 52d-52f). At or below the combined SRD 7,500 non-wage cutoff, no assessment or credit is made. Declared private gains on assets unchanged between purchase and sale do not enter the income base (IB art. 7(1)(c)); a nonzero capitalGains amount requires capitalGainsPrivateUnchanged=true, with business/altered assets excluded. Positive ordinary pensions require pensionOrdinary=true and known non-wage income above the assessment cutoff. With no wages, pensionAmountBasis=netTaxable declares an amount after applicable pension exemptions and deductible costs, included directly in annual income. Otherwise only an income upper bound inside the nil band is accepted and identified as the displayed ledger base; exact taxable pension is not asserted there. Gross pensions outside that bound and special or unclassified pensions remain unsupported. The legacy PIT field remains the payroll projection."] ++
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
