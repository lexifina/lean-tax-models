import SbGlobal.Pit
import TaxKernel.Global2.Vehicle

/-!
# Solomon Islands 2025: company tax (1200) and withholding on payments to non-residents

Source: Inland Revenue Division, Income Tax Act (Cap. 123), reprint as in force at 5 February 2024, held
rate scope for both years is recorded.
* **s. 33 (1)**: ordinary chargeable income of a company incorporated in Solomon Islands is charged at
  "thirty cents for every dollar"; (2) a company not incorporated there is charged "thirty-five cents for every dollar";
  (3) an approved mining company is charged "thirty-five cents in the dollar" notwithstanding (1) and (2).
* **s. 36 (1)**: a resident company deducts tax from dividends: (a) resident shareholders 20 %; (b) non-resident
  shareholders "the rate prescribed in section 33(1)": 30 %.
* **s. 34, Sixth Schedule** (non-resident withholding): interest 15 cents in the dollar; professional services 20 %;
  royalties 15 cents; management services 35 cents; lease of property 10 cents.
  Item (xiii) specifies "zero" for "dividends paid by an approved mining company".
-/

namespace SbGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Income tax on companies",
    sched := Schedule.flat 3000 }

def citStatute : String := "Income Tax Act (Cap. 123) s. 33 (1) (30 cents in the dollar)"

def approvedMining (company : Company) : Bool := company.flags.contains "sbApprovedMiningCompany"

def companyIncomeTax (company : Company) : Charge :=
  let higherRate := { cit with sched := Schedule.flat 3500 }
  if approvedMining company then
    higherRate.citCharge company "Income Tax Act (Cap. 123) s. 33 (3) (35 cents in the dollar); regular company tax"
  else if company.flags.contains "sbIncorporatedAbroad" then
    higherRate.citCharge company "Income Tax Act (Cap. 123) s. 33 (2) (35 cents in the dollar)"
  else cit.citCharge company citStatute

private def paidDividendAmount (year : Nat) (facts : Lean.Json) : Except String Int := do
  let some (paymentYear, _, _) := isoYmd? (strField facts "paymentDate")
    | throw "actual dividend payment date required"
  if paymentYear != year then throw "dividend must be paid in the rule year"
  if !boolField facts "residentCompany" false then throw "Solomon Islands company residence required"
  if !boolField facts "section36Deducted" false then throw "actual section 36 deduction required"
  let rate ← match strField facts "shareholderClass" with
    | "residentIndividual" | "residentCompany" => pure (20 : Int)
    | "residentNoncorporateBody" => pure 30
    | _ => throw "only classified resident shareholders are computed"
  let .ok gross := (facts.getObjVal? "gross").bind Lean.Json.getInt?
    | throw "whole-SBD gross dividend required"
  let .ok withheld := (facts.getObjVal? "taxDeducted").bind Lean.Json.getInt?
    | throw "whole-SBD actual tax deducted required"
  if gross ≤ 0 || withheld * 100 != gross * rate then throw "actual tax must equal the applicable section 36 rate"
  let .ok remitted := (facts.getObjVal? "taxRemitted").bind Lean.Json.getInt?
    | throw "actual tax paid to the Commissioner required"
  if remitted != withheld then throw "correct deducted tax must be paid to the Commissioner"
  return gross

private def paidDividendAssessments (entity : CanonGlobal) : List (Except String Int) :=
  if entity.entity != .company then [] else
    let companyFacts := (entity.raw.getObjVal? "company").toOption.getD Lean.Json.null
    match companyFacts.getObjVal? "sbPaidDividendDeductions" with
    | .error _ => []
    | .ok records => match records.getArr? with
      | .error _ => [.error "sbPaidDividendDeductions must be a list"]
      | .ok items => items.toList.zipIdx.map fun (item, index) =>
        (paidDividendAmount entity.year item).mapError fun why => s!"dividend {index + 1}: {why}"

private def domesticLossAmount (year : Nat) (mining : Bool) (record : Lean.Json) : Except String Int := do
  let .ok origin := (record.getObjVal? "lossYear").bind Lean.Json.getNat?
    | throw "loss year required"
  if origin == 0 || origin >= year then throw "loss must arise in a prior year"
  if ((record.getObjVal? "claimYear").bind Lean.Json.getNat?).toOption != some year then
    throw "shareholder continuity approval must match the rule year"
  if !boolField record "domesticDeductibleLoss" false then throw "established domestic deductible loss required"
  if !boolField record "continuityAccepted" false then throw "Commissioner's shareholder continuity acceptance required"
  let window := if mining && boolField record "approvedMiningWhenIncurred" false then 7 else 5
  if year - origin > window then throw "loss outside the applicable carry-forward window"
  let .ok amount := (record.getObjVal? "remainingLoss").bind Lean.Json.getInt?
    | throw "whole-SBD loss remaining after prior use required"
  if amount < 0 then throw "remaining loss cannot be negative"
  return amount

private def domesticLossAssessments (entity : CanonGlobal) : List (Except String Int) :=
  if entity.entity != .company then [] else
    let facts := (entity.raw.getObjVal? "company").toOption.getD Lean.Json.null
    match facts.getObjVal? "sbDomesticLossCarryForward" with
    | .error _ => []
    | .ok (.arr records) => records.toList.zipIdx.map fun (record, index) =>
      let reference := (strField record "reference").trimAscii
      let result := if !entity.companyOnly then .error "only company-only loss claims handled"
        else if entity.company.lossesForward != 0 then .error "loss ledger cannot be combined with an entered eligible balance"
        else if reference.isEmpty then .error "distinct loss reference required"
        else if (records.toList.filter (fun item => (strField item "reference").trimAscii == reference)).length != 1 then
          .error "duplicate loss reference"
        else domesticLossAmount entity.year (approvedMining entity.company) record
      result.mapError fun why => s!"company loss {index + 1}: {why}"
    | .ok _ => [.error "sbDomesticLossCarryForward must be an array"]

private def companyTaxWithAdjustments (entity : CanonGlobal) (expenseAddBack leaseExpenseAddBack finalLeaseProfit : Int) : Charge :=
  let deduction := ((paidDividendAssessments entity).filterMap Except.toOption).sum
  let ledgerLoss := ((domesticLossAssessments entity).filterMap Except.toOption).sum
  let company := entity.company
  let addBacks := company.addBacks + expenseAddBack + leaseExpenseAddBack
  let profit := company.profit - deduction - finalLeaseProfit
  let carryForward := company.lossesForward + ledgerLoss
  let adjusted := companyIncomeTax { company with profit := profit, addBacks := addBacks, lossesForward := carryForward }
  let dividendNote := if deduction == 0 then "" else
    s!"; Income Tax Act (Cap. 123) s. 18(2)(m): qualifying dividends paid {deduction} SBD; ss. 20(2B), 36"
  let expenseNote := if expenseAddBack == 0 then "" else
    s!"; Income Tax Act (Cap. 123) ss. 18(2A), 20(2B): expenditure disallowed pending correct withholding and payment {expenseAddBack} SBD"
  let leaseExpenseNote := if leaseExpenseAddBack == 0 then "" else
    s!"; Income Tax Act (Cap. 123) ss. 18(1), 20(2B): lease expense disallowed pending payment of correct withholding {leaseExpenseAddBack} SBD"
  let finalLeaseNote := if finalLeaseProfit == 0 then "" else
    s!"; Income Tax Act (Cap. 123) s. 40A(3): net profit removed for final lease withholding {finalLeaseProfit} SBD"
  let lossNote := if ledgerLoss == 0 then "" else
    s!"; Income Tax Act (Cap. 123) s. 19: {ledgerLoss} SBD eligible domestic loss carried forward before current-year use"
  let statute := adjusted.statute ++ dividendNote ++ expenseNote ++ leaseExpenseNote ++ finalLeaseNote ++ lossNote
  { adjusted with base := adjusted.base + deduction, statute := statute }

private def bonusIssueTax (year : Nat) (event : String) (facts : Lean.Json) : Except String Charge := do
  if !boolField facts "residentCompany" false then throw "Solomon Islands company residence required"
  if !["direct", "indirect"].contains (strField facts "commissionerConnection") then
    throw "Commissioner's finding linking the distribution to the capitalised amount required"
  if !["reserveAccount", "profitAndLossAccount", "otherAvailable"].contains (strField facts "capitalisationSource") then
    throw "statutory capitalisation source required"
  if !["allottedPaidUpShares", "creditedUnpaidShares"].contains (strField facts "capitalisationMethod") then
    throw "statutory share capitalisation method required"
  if !["money", "moneysWorth"].contains (strField facts "distributionForm") then
    throw "distribution in money or money's worth required"
  let some (issueYear, issueMonth, issueDay) := isoYmd? (strField facts "capitalisationDate")
    | throw "valid capitalisation date required"
  let some (paidYear, paidMonth, paidDay) := isoYmd? (strField facts "distributionDate")
    | throw "valid distribution date required"
  let issueDate := dayOrd issueYear issueMonth issueDay
  let paidDate := dayOrd paidYear paidMonth paidDay
  if issueDate ≤ 19791231 then throw "capitalisation must be after 31 December 1979"
  if paidYear != year then throw "distribution must be in the rule year"
  if paidDate < issueDate || (paidDate == issueDate && !boolField facts "distributedAfterCapitalisation" false) then
    throw "distribution must be subsequent to capitalisation"
  let .ok amount := (facts.getObjVal? "amount").bind Lean.Json.getInt?
    | throw "positive whole-SBD distributed amount required"
  if amount ≤ 0 || amount % 5 != 0 then throw "positive distributed amount yielding exact whole-SBD tax required"
  return flatCharge .cit "Bonus issue tax" (amount / 5) (base := amount) (event := event)
    (statute := "Income Tax Act (Cap. 123) s. 39(1)–(3) (twenty cents for every dollar distributed)")

private def bonusIssueAssessments (entity : CanonGlobal) : List (Except String Charge) :=
  if entity.entity != .company then [] else
    let companyFacts := (entity.raw.getObjVal? "company").toOption.getD Lean.Json.null
    match companyFacts.getObjVal? "sbBonusIssueDistributions" with
    | .error _ => []
    | .ok records => match records.getArr? with
      | .error _ => [.error "sbBonusIssueDistributions must be a list"]
      | .ok items => items.toList.zipIdx.map fun (item, index) =>
        let event := s!"bonus issue distribution {index + 1}"
        (bonusIssueTax entity.year event item).mapError fun why => event ++ ": " ++ why

def wht : Wht :=
  { name := "Non-resident withholding tax (Cap. 123 s. 34, s. 36)", rules := [
      { kind := .dividend, rateBp := 3000, statute := "Income Tax Act (Cap. 123) s. 36 (1) (b), s. 33 (1) (30 %)" },
      { kind := .interest, rateBp := 1500, statute := "Income Tax Act (Cap. 123) s. 34, Sixth Schedule (i) (15 cents in the dollar)" },
      { kind := .royalty, rateBp := 1500, statute := "Income Tax Act (Cap. 123) s. 34, Sixth Schedule (iii) (15 cents in the dollar)" },
      { kind := .services, rateBp := 2000, statute := "Income Tax Act (Cap. 123) s. 34, Sixth Schedule (ii) professional services (20 %)" }] }

private def miningWht : Wht :=
  { wht with rules := WhtRule.zero .dividend "Income Tax Act (Cap. 123) s. 34, Sixth Schedule (xiii): dividends paid by an approved mining company (zero)" :: wht.rules }

private def managementWht : Wht :=
  { wht with rules := [{ kind := .other, rateBp := 3500, statute := "Income Tax Act (Cap. 123) ss. 34, 38 (1)–(3), Sixth Schedule (xiv): income from management services (35 cents in the dollar)" }] }

private def expenseRemittanceAddBack (year : Nat) (payment evidence : Lean.Json) : Except String Int := do
  let kind := strField payment "kind"
  if !["interest", "royalty", "managementServices"].contains kind || strField payment "recipientState" == "SB" then
    throw "only non-resident interest, royalty and management payments are computed"
  let some (paidYear, _, _) := isoYmd? (strField evidence "paymentDate")
    | throw "actual payment date required"
  if paidYear != year then throw "payment must be in the rule year"
  let .ok gross := (payment.getObjVal? "amount").bind Lean.Json.getInt?
    | throw "whole-SBD gross payment required"
  let .ok booked := (evidence.getObjVal? "otherwiseAllowableExpenseInProfit").bind Lean.Json.getInt?
    | throw "linked otherwise allowable expenditure still deducted in profit required"
  if booked < 0 || booked > gross then throw "linked expenditure must be between zero and gross payment"
  let schedule := if kind == "managementServices" then managementWht else wht
  let some rule := schedule.ruleFor (parsePayment payment)
    | throw "ordinary statutory withholding rate required"
  let .ok required := (evidence.getObjVal? "statutoryTaxRequired").bind Lean.Json.getInt?
    | throw "established withholding obligation required"
  if required ≤ 0 || required * 10000 != gross * rule.rateBp then
    throw "established positive withholding must match the exact ordinary statutory amount"
  let .ok deducted := (evidence.getObjVal? "taxDeducted").bind Lean.Json.getInt?
    | throw "actual deducted tax required, including known zero"
  let .ok remitted := (evidence.getObjVal? "taxRemitted").bind Lean.Json.getInt?
    | throw "actual tax paid to the Commissioner required, including known zero"
  if remitted < 0 || deducted < remitted || deducted > required then
    throw "deducted and paid amounts must reconcile with the known tax obligation"
  return if remitted == required then 0 else booked

private def expenseRemittanceAssessments (entity : CanonGlobal) : List (Except String Int) :=
  if entity.entity != .company then [] else
    let companyFacts := (entity.raw.getObjVal? "company").toOption.getD Lean.Json.null
    (arrField companyFacts "paymentsAbroad").toList.zipIdx.filterMap fun (payment, index) =>
      if strField payment "kind" == "propertyLease" then none else
      (payment.getObjVal? "sbExpenseRemittance").toOption.map fun evidence =>
        (expenseRemittanceAddBack entity.year payment evidence).mapError fun why => s!"payment {index + 1}: {why}"

private def propertyLeaseRight (right : String) : Bool :=
  ["sublease", "landLicence", "landConcession", "landPermission", "easement", "otherLandUseRight",
    "agreementForLandConcession"].contains right

private def nonresidentPropertyLeaseRateBp : Int := 1000

private def residentLeaseLetterWaivedGross (year paymentDay : Nat) (payeeClass : String) (ordinaryGross : Int)
    (facts : Lean.Json) : Except String (Option Int) := do
  let .ok letter := facts.getObjVal? "sbWithholdingExemption" | return none
  if (strField letter "reference").isEmpty || !boolField letter "commissionerApproved" false then return none
  if ((letter.getObjVal? "incomeYear").bind Lean.Json.getNat?).toOption != some year then return none
  let supplied := strField letter "suppliedToTenantOn"
  if !TaxKernel.Global.validDate supplied then return none
  let some suppliedDay := TaxKernel.Global.dateKey? supplied | return none
  if suppliedDay > paymentDay then return none
  let full := boolField letter "coversThisPaymentInFull" false
  let partialCoverage := boolField letter "appliesInPart" false
  if !full && !partialCoverage then return none
  if payeeClass != "residentCompany" then throw "approved alternative arrangements handled only for company landlords"
  let amountField := letter.getObjVal? "withholdingWaivedGross"
  if full then
    if partialCoverage || amountField.isOk then throw "conflicting full and partial withholding coverage"
    return some ordinaryGross
  let .ok amount := amountField.bind Lean.Json.getInt?
    | throw "partial alternative arrangement requires the documented whole-SBD amount waived"
  if amount <= 0 || amount >= ordinaryGross then
    throw "partial amount waived must be strictly within the otherwise withholdable gross"
  return some amount

private def residentLeaseCharge (year : Nat) (event : String) (facts : Lean.Json) : Except String (Option Charge) := do
  let some (paymentYear, paymentMonth, paymentDate) := isoYmd? (strField facts "paymentDate")
    | throw "actual lease payment date required"
  if paymentYear != year then throw "payment must be in the rule year"
  if !boolField facts "payerResident" false then throw "Solomon Islands payer residence required"
  let payeeClass := strField facts "payeeClass"
  let heading ← match payeeClass with
    | "residentCompany" => pure Oecd.cit
    | "residentIndividual" | "residentNoncorporateBody" => pure Oecd.pit
    | _ => throw "Solomon Islands resident payee classification required"
  if strField facts "propertyState" != "SB" then throw "only rights over Solomon Islands land are handled"
  if !propertyLeaseRight (strField facts "right") then
    throw "qualifying land right under section 37(7) required"
  let regime := strField facts "regime"
  if regime != "ordinary" && (regime != "provisional" || payeeClass != "residentCompany") then
    throw "secondary employment and other alternative payment arrangements not handled"
  let .ok gross := (facts.getObjVal? "gross").bind Lean.Json.getInt?
    | throw "whole-SBD payment before deductions required"
  let .ok exempt := (facts.getObjVal? "exemptGross").bind Lean.Json.getInt?
    | throw "established exempt portion included in gross required, zero if none"
  if gross < 0 || exempt < 0 || exempt > gross then throw "exempt portion must be between zero and gross payment"
  if gross == 0 then return none
  let ordinaryGross := gross - exempt
  let waived ← residentLeaseLetterWaivedGross year (dayOrd paymentYear paymentMonth paymentDate) payeeClass ordinaryGross facts
  if waived == some ordinaryGross then
    return some (charge heading "Resident withholding tax on lease of property" gross (fun _ => 0) (· / 10)
      (event := event) (bearer := .withheld)
      (statute := "Income Tax Act (Cap. 123) s. 37(1) second proviso: full Commissioner-approved withholding exemption"))
  let net := ordinaryGross - waived.getD 0
  if net % 10 != 0 then throw "nonexempt portion must yield exact whole-SBD withholding"
  let ordinaryStatute := "Income Tax Act (Cap. 123) ss. 37(1), (2)(d), (7), Seventh Schedule (iv) (10 cents in the dollar)"
  let coverage := waived.map fun amount => s!"; s. 37(1) second proviso: partial Commissioner-approved withholding exemption ({amount} SBD of gross)"
  return some (charge heading "Resident withholding tax on lease of property" gross (fun _ => net) (· / 10)
    (event := event) (bearer := .withheld)
    (statute := ordinaryStatute ++ coverage.getD ""))

private def residentLeaseRecords (entity : CanonGlobal) : List (Lean.Json × Except String (Option Charge)) :=
  if entity.entity != .company then [] else
    let facts := (entity.raw.getObjVal? "company").toOption.getD Lean.Json.null
    match facts.getObjVal? "sbResidentLeasePayments" with
    | .error _ => []
    | .ok records => match records.getArr? with
      | .error _ => [(Lean.Json.null, .error "sbResidentLeasePayments must be an array")]
      | .ok items => items.toList.zipIdx.map fun (item, index) =>
        let event := s!"resident lease payment {index + 1}"
        let reference := strField item "reference"
        let result : Except String (Option Charge) := if !entity.companyOnly then .error "only company-only payer records handled"
          else if reference.isEmpty then .error "distinct domestic payment reference required"
          else if (items.toList.filter (fun row => strField row "reference" == reference)).length != 1 then
            .error "duplicate resident lease payment reference"
          else residentLeaseCharge entity.year event item
        (item, result.mapError fun why => event ++ ": " ++ why)

private def leaseExpenseAddBack (gross ordinaryTax : Int) (evidence : Lean.Json) : Except String Int := do
  let .ok booked := (evidence.getObjVal? "otherwiseAllowableExpenseInProfit").bind Lean.Json.getInt?
    | throw "otherwise allowable expense still deducted in profit required"
  if booked < 0 || booked > gross then throw "linked expense must be between zero and gross payment"
  let .ok required := (evidence.getObjVal? "statutoryTaxRequired").bind Lean.Json.getInt?
    | throw "established statutory withholding required, including known zero"
  if required != ordinaryTax then throw "established tax must match ordinary statutory withholding"
  let .ok deducted := (evidence.getObjVal? "taxDeducted").bind Lean.Json.getInt?
    | throw "actual deducted tax required, including known zero"
  let .ok remitted := (evidence.getObjVal? "taxRemitted").bind Lean.Json.getInt?
    | throw "actual tax paid to the Commissioner required, including known zero"
  if remitted < 0 || deducted < remitted || deducted > required then
    throw "deducted and paid amounts must reconcile with the known tax obligation"
  return if remitted == required then 0 else booked

private def residentLeaseExpenseAddBack (assessed : Option Charge) (payment evidence : Lean.Json) : Except String Int := do
  let gross := (assessed.map (·.base)).getD 0
  let taxable := (assessed.map (·.relieved)).getD 0
  if taxable != 0 && taxable != gross && ((payment.getObjVal? "exemptGross").bind Lean.Json.getInt?).toOption != some 0 then
    throw "partially exempt lease expense not handled"
  leaseExpenseAddBack gross ((assessed.map (·.due)).getD 0) evidence

private def residentLeaseExpenseAssessments
    (records : List (Lean.Json × Except String (Option Charge))) : List (Except String Int) :=
  records.zipIdx.filterMap fun ((item, payer), index) =>
    (item.getObjVal? "sbExpenseRemittance").toOption.map fun evidence =>
      match payer with
      | .error why => .error why
      | .ok assessed => (residentLeaseExpenseAddBack assessed item evidence).mapError fun why =>
        s!"resident lease payment {index + 1}: {why}"

private def nonresidentLeaseExpenseAddBack (year : Nat) (payment evidence : Lean.Json) : Except String Int := do
  let recipient := strField payment "recipientState"
  if recipient.isEmpty || recipient == "SB" || !boolField evidence "payeeNonresident" false then
    throw "established nonresident payee required"
  if strField payment "propertyState" != "SB" || !propertyLeaseRight (strField payment "right") then
    throw "qualifying right over Solomon Islands land required"
  let some (paidYear, _, _) := isoYmd? (strField evidence "paymentDate")
    | throw "actual lease payment date required"
  if paidYear != year then throw "payment must be in the rule year"
  if strField evidence "regime" != "ordinary" || ((evidence.getObjVal? "exemptGross").bind Lean.Json.getInt?).toOption != some 0 then
    throw "ordinary wholly nonexempt lease payment required"
  let .ok gross := (payment.getObjVal? "amount").bind Lean.Json.getInt?
    | throw "whole-SBD gross lease payment required"
  let scaled := gross * nonresidentPropertyLeaseRateBp
  if gross < 0 || scaled % 10000 != 0 then throw "nonnegative gross yielding exact whole-SBD withholding required"
  leaseExpenseAddBack gross (scaled / 10000) evidence

private def nonresidentLeaseExpenseAssessments (entity : CanonGlobal) : List (Except String Int) :=
  if entity.entity != .company then [] else
    let facts := (entity.raw.getObjVal? "company").toOption.getD Lean.Json.null
    let payments := (arrField facts "paymentsAbroad").toList
    payments.zipIdx.filterMap fun (payment, index) =>
      if strField payment "kind" != "propertyLease" then none else
        (payment.getObjVal? "sbExpenseRemittance").toOption.map fun evidence =>
          let reference := strField payment "reference"
          let result : Except String Int := if !entity.companyOnly then .error "only company-only payer records handled"
            else if reference.isEmpty then .error "distinct outbound lease payment reference required"
            else if (payments.filter (fun row => strField row "reference" == reference)).length != 1 then
              .error "duplicate outbound lease payment reference"
            else nonresidentLeaseExpenseAddBack entity.year payment evidence
          result.mapError fun why => s!"outbound lease payment {index + 1}: {why}"

private structure NonresidentFinalLease where
  netProfit : Int
  finalCharge : Option Charge

private def nonresidentFinalLease (year : Nat) (event : String) (allReceipts : List Lean.Json)
    (facts : Lean.Json) : Except String NonresidentFinalLease := do
  if ((facts.getObjVal? "incomeYear").bind Lean.Json.getNat?).toOption != some year then
    throw "property receipt year must match the rule year"
  if !boolField facts "recipientNonresidentUnderSection2" false then throw "nonresident company required under section 2"
  if ((facts.getObjVal? "receivesThroughSbPe").bind Lean.Json.getBool?).toOption != some false then
    throw "established absence of a relevant Solomon Islands permanent establishment required"
  if strField facts "propertyState" != "SB" || !propertyLeaseRight (strField facts "right") then
    throw "qualifying right over Solomon Islands land required"
  if strField facts "regime" != "ordinary" || ((facts.getObjVal? "exemptGross").bind Lean.Json.getInt?).toOption != some 0 then
    throw "ordinary wholly nonexempt lease receipts required"
  if !boolField facts "grossIncludedBeforeWithholding" false then
    throw "ordinary company profit must include gross receipts before withholding, net of the stated expenses only"
  let .ok gross := (facts.getObjVal? "gross").bind Lean.Json.getInt? | throw "whole-SBD property gross required"
  let .ok expense := (facts.getObjVal? "expenseAlreadyNetInProfit").bind Lean.Json.getInt?
    | throw "linked property expense already deducted in profit required"
  if expense < 0 || expense > gross then throw "net property losses and negative expenses not handled"
  let .ok (.arr receipts) := facts.getObjVal? "annualPayments" | throw "reconciled property-year payment ledger required"
  let mut total := 0
  let mut tax := 0
  for receipt in receipts do
    let reference := strField receipt "reference"
    if reference.isEmpty || (allReceipts.filter (fun item => strField item "reference" == reference)).length != 1 then
      throw "distinct nonoverlapping receipt reference required"
    let some (paidYear, _, _) := isoYmd? (strField receipt "paymentDate") | throw "actual receipt date required"
    if paidYear != year then throw "receipt must be in the rule year"
    let .ok amount := (receipt.getObjVal? "gross").bind Lean.Json.getInt? | throw "whole-SBD receipt gross required"
    let .ok deducted := (receipt.getObjVal? "taxDeducted").bind Lean.Json.getInt? | throw "actual tax deducted required"
    let .ok remitted := (receipt.getObjVal? "taxRemitted").bind Lean.Json.getInt?
      | throw "actual tax paid to the Commissioner required"
    if amount ≤ 0 || deducted ≤ 0 || deducted * 10000 != amount * nonresidentPropertyLeaseRateBp || remitted != deducted then
      throw "final tax requires correct whole-SBD deduction and full remittance for each receipt"
    total := total + amount
    tax := tax + remitted
  if total != gross then throw "receipt gross must reconcile to full property-year gross"
  let finalCharge := if tax == 0 then none else some (flatCharge .cit "Final nonresident withholding on lease of property" tax
    (base := gross) (event := event)
    (statute := "Income Tax Act (Cap. 123) ss. 38(1), (3)(j), 40A(1)(e), (3); Sixth Schedule (xv); L.N. 15 and 16 of 2018"))
  return { netProfit := gross - expense, finalCharge }

private def nonresidentFinalLeaseAssessments (entity : CanonGlobal) : List (Except String NonresidentFinalLease) :=
  if entity.entity != .company then [] else
    let facts := (entity.raw.getObjVal? "company").toOption.getD Lean.Json.null
    match facts.getObjVal? "sbNonresidentLeaseReceived" with
    | .error _ => []
    | .ok (.arr properties) =>
      let rows := properties.toList
      let allReceipts := rows.flatMap (fun item => (arrField item "annualPayments").toList)
      rows.zipIdx.map fun (row, index) =>
        let event := s!"nonresident lease property {index + 1}"
        let reference := strField row "propertyReference"
        let result : Except String NonresidentFinalLease :=
          if !entity.companyOnly || !entity.company.flags.contains "sbIncorporatedAbroad" then
            .error "separate company landlord incorporated abroad required"
          else if reference.isEmpty || (rows.filter (fun item => strField item "propertyReference" == reference)).length != 1 then
            .error "unique property-year reference required"
          else nonresidentFinalLease entity.year event allReceipts row
        result.mapError fun why => event ++ ": " ++ why
    | .ok _ => [.error "sbNonresidentLeaseReceived must be a property-year array"]

private def leaseCreditAmount (year : Nat) (facts : Lean.Json) : Except String Int := do
  if ((facts.getObjVal? "incomeYear").bind Lean.Json.getNat?).toOption != some year then
    throw "assessed rent must belong to the rule year"
  if !boolField facts "payerResident" false || !boolField facts "residentCompany" false then
    throw "Solomon Islands resident payer and company landlord required"
  if strField facts "propertyState" != "SB" || !["sublease", "landLicence", "landConcession",
      "landPermission", "easement", "otherLandUseRight", "agreementForLandConcession"].contains (strField facts "right") then
    throw "qualifying land right over Solomon Islands land required"
  if strField facts "regime" != "ordinary" then throw "only ordinary resident rent withholding handled"
  if !boolField facts "grossIncludedBeforeWithholding" false then
    throw "company profit must represent rent before withholding, net of any allowable expenses"
  let .ok gross := (facts.getObjVal? "gross").bind Lean.Json.getInt?
    | throw "documented whole-SBD gross rent required"
  let .ok exempt := (facts.getObjVal? "exemptGross").bind Lean.Json.getInt?
    | throw "established wholly nonexempt rent required"
  if gross < 0 || exempt != 0 then throw "only wholly nonexempt, nonnegative rent handled"
  let .ok withheld := (facts.getObjVal? "taxDeducted").bind Lean.Json.getInt?
    | throw "documented whole-SBD deduction required"
  let .ok remitted := (facts.getObjVal? "taxRemitted").bind Lean.Json.getInt?
    | throw "actual remittance to the Commissioner required"
  if withheld != remitted || withheld * 10 != gross then
    throw "only correct deduction and full remittance handled"
  if withheld > 0 && !boolField facts "annualCertificateAttached" false then
    throw "annual tax deduction certificate must be attached to the return"
  return withheld

private def leaseCreditAssessments (entity : CanonGlobal) : List (Except String Int) :=
  if entity.entity != .company then [] else
    let facts := (entity.raw.getObjVal? "company").toOption.getD Lean.Json.null
    match facts.getObjVal? "sbResidentLeaseReceived" with
    | .error _ => []
    | .ok (.arr records) => records.toList.zipIdx.map fun (row, index) =>
        let reference := strField row "reference"
        let result := if !entity.companyOnly then .error "only company-only landlord records handled"
          else if reference.isEmpty then .error "distinct nonoverlapping withholding reference required"
          else if (records.toList.filter (fun item => strField item "reference" == reference)).length != 1 then
            .error "duplicate withheld tax reference"
          else leaseCreditAmount entity.year row
        result.mapError fun why => s!"resident lease received {index + 1}: {why}"
    | .ok _ => [.error "sbResidentLeaseReceived must be an array"]

private def withLeaseCredit (entity : CanonGlobal) (ordinary : Charge) : Charge :=
  let eligible := ((leaseCreditAssessments entity).filterMap Except.toOption).sum
  if eligible == 0 then ordinary else
    let applied := min eligible (pos ordinary.due)
    let excess := eligible - applied
    let pending := if excess == 0 then "" else s!"; {excess} SBD excess not applied in this assessment"
    let statute := ordinary.statute ++ "; Income Tax Act (Cap. 123) ss. 38G(2), 40(1)-(3): non-final resident lease credit" ++ pending
    { ordinary with credit := ordinary.credit + applied, due := ordinary.due - applied, statute := statute }

private def provisionalLeaseCreditAmount (year : Nat) (facts : Lean.Json) : Except String Int := do
  if !boolField facts "residentCompany" false then throw "Solomon Islands resident company landlord required"
  if !boolField facts "alternativeArrangementApproved" false then throw "approved alternative arrangement for this year required"
  if !boolField facts "section83Instalment" false then throw "documented section 83(5) instalment for this company required"
  if ((facts.getObjVal? "incomeYear").bind Lean.Json.getNat?).toOption != some year then
    throw "instalment must be allocated to the rule year"
  let paidOn := strField facts "paidOn"
  if !TaxKernel.Global.validDate paidOn then throw "actual payment date required"
  let some (paidYear, _, _) := isoYmd? paidOn | throw "actual payment date required"
  if paidYear != year then throw "payment dates outside the assessment year not handled"
  let .ok amount := (facts.getObjVal? "amountPaidToIRD").bind Lean.Json.getInt?
    | throw "actual whole-SBD amount paid to the Commissioner required"
  if amount < 0 then throw "actual instalment cannot be negative"
  return amount

private def provisionalLeaseCreditAssessments (entity : CanonGlobal) : List (Except String Int) :=
  if entity.entity != .company then [] else
    let facts := (entity.raw.getObjVal? "company").toOption.getD Lean.Json.null
    match facts.getObjVal? "sbProvisionalIncomeTaxPayments" with
    | .error _ => []
    | .ok (.arr records) =>
      let withholdingClaim := (leaseCreditAssessments entity).any fun result => result.toOption != some 0
      records.toList.zipIdx.map fun (record, index) =>
        let reference := strField record "reference"
        let result := if !entity.companyOnly then .error "only company-only landlord records handled"
          else if reference.trimAscii.isEmpty then .error "distinct instalment receipt reference required"
          else if (records.toList.filter (fun item => (strField item "reference").trimAscii == reference.trimAscii)).length != 1 then
            .error "duplicate instalment receipt reference"
          else do
            let amount ← provisionalLeaseCreditAmount entity.year record
            if amount > 0 && withholdingClaim then throw "combined withholding and provisional claims not handled"
            return amount
        result.mapError fun why => s!"provisional lease instalment {index + 1}: {why}"
    | .ok _ => [.error "sbProvisionalIncomeTaxPayments must be an array"]

private def withProvisionalLeaseCredit (entity : CanonGlobal) (ordinary : Charge) : Charge :=
  let eligible := ((provisionalLeaseCreditAssessments entity).filterMap Except.toOption).sum
  if eligible == 0 then ordinary else
    let applied := min eligible (pos ordinary.due)
    let excess := eligible - applied
    let pending := if excess == 0 then "" else s!"; {excess} SBD excess not applied in this assessment"
    let statute := ordinary.statute ++ "; Income Tax Act (Cap. 123) s. 83(6): paid provisional income tax credit" ++ pending
    { ordinary with credit := ordinary.credit + applied, due := ordinary.due - applied, statute := statute }

def withScopeNotes (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args entity => model.unsupported args entity ++
      (if entity.entity == .company && approvedMining entity.company then
        ["Income Tax Act (Cap. 123) s. 35A and Ninth Schedule: additional profits tax for approved mining companies not modelled"]
      else []) ++ (bonusIssueAssessments entity).filterMap (fun result => match result with
        | .ok _ => none
        | .error why => some ("Income Tax Act (Cap. 123) s. 39 not modelled (incomplete): " ++ why)) ++
      (paidDividendAssessments entity).filterMap (fun result => match result with
        | .ok _ => none
        | .error why => some ("Income Tax Act (Cap. 123) s. 18(2)(m) not modelled (incomplete): " ++ why)) ++
      (expenseRemittanceAssessments entity).filterMap (fun result => match result with
        | .ok _ => none
        | .error why => some ("Income Tax Act (Cap. 123) ss. 18(2A), 20(2B) not modelled (incomplete): " ++ why)) ++
      (residentLeaseRecords entity).filterMap (fun (_, result) => match result with
        | .ok _ => none
        | .error why => some ("Income Tax Act (Cap. 123) s. 37(2)(d) not modelled (incomplete): " ++ why)) ++
      (residentLeaseExpenseAssessments (residentLeaseRecords entity)).filterMap (fun result => match result with
        | .ok _ => none
        | .error why => some ("Income Tax Act (Cap. 123) s. 20(2B) resident lease expense not modelled (incomplete): " ++ why)) ++
      (nonresidentLeaseExpenseAssessments entity).filterMap (fun result => match result with
        | .ok _ => none
        | .error why => some ("Income Tax Act (Cap. 123) s. 20(2B) nonresident lease expense not modelled (incomplete): " ++ why)) ++
      (nonresidentFinalLeaseAssessments entity).filterMap (fun result => match result with
        | .ok _ => none
        | .error why => some ("Income Tax Act (Cap. 123) s. 40A nonresident lease settlement not modelled (incomplete): " ++ why)) ++
      (leaseCreditAssessments entity).filterMap (fun result => match result with
        | .ok _ => none
        | .error why => some ("Income Tax Act (Cap. 123) s. 40 resident lease credit not modelled (incomplete): " ++ why)) ++
      (provisionalLeaseCreditAssessments entity).filterMap (fun result => match result with
        | .ok _ => none
        | .error why => some ("Income Tax Act (Cap. 123) s. 83 provisional lease credit not modelled (incomplete): " ++ why)) ++
      (domesticLossAssessments entity).filterMap (fun result => match result with
        | .ok _ => none
        | .error why => some ("Income Tax Act (Cap. 123) s. 19 domestic loss not modelled (incomplete): " ++ why)) }

private def classifiedPaymentCharge (rateBp : Int) (statute : String) (facts : Lean.Json) (payment : Payment) (index : Nat) : Charge :=
  let exactAmount := match (facts.getObjVal? "amount").bind Lean.Json.getInt? with
    | .ok amount => decide (0 ≤ amount ∧ amount * rateBp % 10000 = 0)
    | .error _ => false
  let schedule := if exactAmount && strField facts "recipientState" != "SB" then
    { wht with rules := [{ kind := .other, rateBp, statute }] }
    else wht
  schedule.chargeOf payment index

private def outgoingWithholding (entity : CanonGlobal) : List Charge :=
  let companyFacts := (entity.raw.getObjVal? "company").toOption.getD Lean.Json.null
  let paymentFacts := arrField companyFacts "paymentsAbroad"
  let ordinary := if approvedMining entity.company then miningWht else wht
  entity.company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    let facts := (paymentFacts[index]?).getD Lean.Json.null
    let kind := strField facts "kind"
    match kind with
    | "managementServices" => managementWht.chargeOf payment index
    | "contracting" => classifiedPaymentCharge 750
        "Income Tax Act (Cap. 123) ss. 34, 38 (1), (2), (3)(d), Sixth Schedule (iv): income from contracting (7½ cents in the dollar)" facts payment index
    | "propertyLease" => classifiedPaymentCharge nonresidentPropertyLeaseRateBp
        "Income Tax Act (Cap. 123) ss. 34, 38 (1), (3)(j), Sixth Schedule (xv); L.N. 15 and 16 of 2018 (10 cents in the dollar)" facts payment index
    | "equipmentLease" | "fishingVesselHire" | "aircraftLease" => classifiedPaymentCharge 1500
        "Income Tax Act (Cap. 123) ss. 34, 38 (1)–(3), Sixth Schedule (x): lease income (15 cents in the dollar)" facts payment index
    | "transportCarriage" =>
      if strField facts "embarkationState" == "SB" && !boolField facts "transshipmentOnly" true
        && ["ship", "aircraft"].contains (strField facts "carriageMode")
        && ["owner", "charterer"].contains (strField facts "carrierRole")
        && ["passengers", "cargo", "mail"].contains (strField facts "carriageType") then
        classifiedPaymentCharge 500
          "Income Tax Act (Cap. 123) ss. 34, 38 (1), (2), (3)(e), Sixth Schedule (v): ship or aircraft carriage (5 cents in the dollar)" facts payment index
      else ordinary.chargeOf payment index
    | "riskInsurance" | "cargoInsurance" =>
      let sourceField := if kind == "riskInsurance" then "riskState" else "loadingState"
      if strField facts "insuranceClass" == "directNonLife" && strField facts sourceField == "SB" && payment.toCompany then
        classifiedPaymentCharge 1500
          "Income Tax Act (Cap. 123) ss. 34, 38 (1), (2), (3)(f), Sixth Schedule (vi): insurance premiums (15 cents in the dollar)" facts payment index
      else ordinary.chargeOf payment index
    | "filmHire" => classifiedPaymentCharge 500
        "Income Tax Act (Cap. 123) ss. 34, 38 (1), (3)(g), Sixth Schedule (vii): rent for the hiring of films (5 cents in the dollar)" facts payment index
    | "poleAndLineCrew" | "longlineCrew" | "purseSeineCrew" =>
      if entity.companyOnly && !payment.toCompany && boolField facts "sbCrewNonResidentTreatment" false then
        if kind == "purseSeineCrew" then
          classifiedPaymentCharge 1500
            "Income Tax Act (Cap. 123) ss. 2, 34, 38 (1), Sixth Schedule (ix): foreign purse seine crew remuneration (15 cents in the dollar)" facts payment index
        else
          classifiedPaymentCharge 1000
            "Income Tax Act (Cap. 123) ss. 2, 34, 38 (1), Sixth Schedule (viii): foreign pole and line or longline crew remuneration (10 cents in the dollar)" facts payment index
      else ordinary.chargeOf payment index
    | _ => ordinary.chargeOf payment index

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       let expenseAddBack := ((expenseRemittanceAssessments g).filterMap Except.toOption).sum
       let leaseRecords := residentLeaseRecords g
       let leaseExpenses := residentLeaseExpenseAssessments leaseRecords ++ nonresidentLeaseExpenseAssessments g
       let leaseExpenseAddBack := (leaseExpenses.filterMap Except.toOption).sum
       let finalLeases := (nonresidentFinalLeaseAssessments g).filterMap Except.toOption
       let finalLeaseProfit := (finalLeases.map (·.netProfit)).sum
       let ordinary := companyTaxWithAdjustments g expenseAddBack leaseExpenseAddBack finalLeaseProfit
       [withProvisionalLeaseCredit g (withLeaseCredit g ordinary)]
       ++ outgoingWithholding g
       ++ (bonusIssueAssessments g).filterMap Except.toOption
       ++ leaseRecords.filterMap (fun (_, result) => result.toOption.join)
       ++ finalLeases.filterMap (·.finalCharge) }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

#guard cit.citTax { profit := 1000000 } == 300000
#guard wht.amount { kind := .dividend, amount := 1000 } == 300
#guard wht.amount { kind := .interest, amount := 1000 } == 150
#guard miningWht.amount { kind := .dividend, amount := 1000 } == 0
#guard miningWht.amount { kind := .interest, amount := 1000 } == 150
#guard managementWht.amount { kind := .other, amount := 1000 } == 350

end SbGlobal.Corporate
