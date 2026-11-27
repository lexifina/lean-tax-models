import TaxKernel.World
import TaxKernel.Global.LineGuard

/-!
# Solomon Islands: income tax on individuals, Income Tax Act (Cap. 123), year 2025

Sources (official: Inland Revenue Division, ird.gov.sb "Tax Legislation", `INCOME-TAX-ACT-CAP-123.pdf`: "REPRINT ...
As in force at: 5 February 2024 ... Reprint authorised by the Attorney General and published under the Legislation Act
2023"):
* s 28(1): "an individual is entitled to a personal exemption for a year of $30,080.00" (endnotes: s 28 last amended
  by Act No. 4 of 2019, commenced 1 January 2020); (1A) "Subsection (1) applies only to payments made under tax
  deduction provisions other than section 38" (s 38: non-resident withholding).
* s 32: "tax on the chargeable income ... of an individual for any year shall be charged at the rates specified in
  the Fifth Schedule after the application of the personal exemption amount provided for in section 28: Provided that
  where the tax owing to or by any individual for any year, after subtracting all tax paid by him by deduction or
  otherwise, is less than five dollars the amount of tax shall be increased or decreased ... for the purpose of
  cancelling such tax."
* Fifth Schedule (s 32; endnote "amd by Act No. 14 of 1999"): "RATES OF INDIVIDUAL INCOME TAX | Income Bracket | Rate
  | $1 to $15,000.00 | $0.11 | $15,001.00 to $30,000.00 | $0.23 | $30,001.00 to $60,000.00 | $0.35 | $60,001.00 and
  over | $0.40".
Reading: the bracket rates apply to the part of the income in each bracket (graduated, default); the alternative that
the whole income bears the rate of its bracket (slab) is the input `sbReading: "slab"` (statute-visible ambiguity:
the Schedule does not say "on the next" or "on the excess").
National Provident Fund Act (Cap. 109), Attorney General authorised reprint as at 5 February 2024, both year keys:
s. 13(1)(a) "earned less than $20.00; or ... worked for fewer than 6 days"; Second Schedule "five cents in respect
of each complete dollar in the amount of such wages" recoverable under ss. 13(2) and 15. For ordinary payroll
months with statutory facts available, use the earned amount, days and s. 2 wage base separately per employer.
-/

namespace SbTax
open TaxKernel

/-- s 28(1). -/
def personalExemption : Int := 30080
/-- Fifth Schedule, graduated reading. -/
def sched : Schedule := Schedule.ofList [(0, 1100), (15000, 2300), (30000, 3500), (60000, 4000)]
/-- Fifth Schedule, slab reading: the bracket's rate on the whole amount. -/
def slabRate (amount : Int) (scale : Int := 1) : Int :=
  if amount ≤ 15000 * scale then 1100 else if amount ≤ 30000 * scale then 2300
  else if amount ≤ 60000 * scale then 3500 else 4000
def slabTax (x : Int) : Int := divR .down (slabRate x * pos x) BP
/-- SINPF Act Second Schedule: employee 5 cents per complete dollar of the month's wages; none under $20 a month. -/
def npfCentsPerDollar : Int := 5
def npfMinMonth : Int := 20
def npfMonthCents (mCents : Int) : Int :=
  if mCents < npfMinMonth * 100 then 0 else npfCentsPerDollar * (mCents / 100)
def npfYear (w : Int) : Int := if w ≤ 0 then 0 else divR .down (perPeriod 12 npfMonthCents (w * 100)) 100

private def npfWhole (row : Lean.Json) (key : String) : Except String Int := do
  match ← row.getObjVal? key with
  | .num number =>
    let scale := (10 : Int) ^ number.exponent
    if number.mantissa ≥ 0 && number.mantissa % scale == 0 then return number.mantissa / scale
    throw s!"{key} must be a nonnegative integer"
  | _ => throw s!"{key} must be a nonnegative integer"

private def npfPayroll (value : Lean.Json) : Except String Int := do
  let .arr months := value | throw "expected a complete array of ordinary payroll months"
  let mut seen : List (String × Int) := []
  let mut total := 0
  for row in months do
    let .str employer ← row.getObjVal? "employer" | throw "missing employer identifier"
    let month ← npfWhole row "month"
    let days ← npfWhole row "daysWorked"
    let earned ← npfWhole row "earnedCents"
    let wages ← npfWhole row "statutoryWageDollars"
    if employer.isEmpty || month < 1 || month > 12 || days > 31 then
      throw "invalid employer, month or days worked"
    if seen.contains (employer, month) then throw "duplicate employer and month"
    seen := (employer, month) :: seen
    if days ≥ 6 && earned ≥ npfMinMonth * 100 then
      total := total + npfCentsPerDollar * wages
  return total

private def npfHousehold (c : Canon) : Int × List (String × Lean.Json) × List String :=
  if let some override := c.int? "sbNpfEmployee" then
    (override, [], [])
  else
    let adults := arrField c.raw "adults"
    let payroll := c.adults.zipIdx.map fun (adult, index) =>
      match (adults[index]?.getD Lean.Json.null).getObjVal? "sbNpfPayrollMonths" with
      | .ok value => (0, some (npfPayroll value))
      | .error _ => (npfYear (pos adult.wages), none)
    let cents := sumInts (payroll.map fun (_, amount) => (amount.bind Except.toOption).getD 0)
    let detail := if payroll.any (fun (_, amount) => (amount.bind Except.toOption).isSome) then
      [Out.d "npfPayrollRecoveryCents" cents] else []
    let notes := payroll.filterMap fun (_, amount) =>
      match amount with
      | some (.error message) => some ("National Provident Fund payroll not computed: " ++ message)
      | _ => none
    let annualNote := if payroll.any (fun (_, amount) => amount.isNone) && payroll.any (fun (_, amount) => amount.isSome) then
      ["National Provident Fund: adults without payroll records use an equal-month annual estimate"] else []
    (sumInts (payroll.map Prod.fst) + divR .down cents 100, detail, notes ++ annualNote)

structure Person where
  chargeable : Int
  taxable : Int
  tax : Int
  taxExact : Bool
  maintenanceDeducted : Int := 0
  maintenanceAffected : Bool := false
  maintenanceReceived : Int := 0
  maintenanceUnread : List String := []

private def employerCostsInWages (wages : Int) (adult : Lean.Json) : Except String Int := do
  let .ok facts := adult.getObjVal? "sbEmployerPaidAmountsInWages" | return 0
  let .arr records := facts | throw "expected an array of separate direct employer payments"
  let mut seen : List String := []
  let mut excluded := 0
  for row in records do
    let text := fun (key : String) => ((row.getObjVal? key).bind Lean.Json.getStr?).toOption.getD ""
    let reference := text "reference"
    if reference.isEmpty || seen.contains reference then throw "missing or duplicate payment reference"
    seen := reference :: seen
    let .ok amount := (row.getObjVal? "amountIncludedInWages").bind Lean.Json.getInt?
      | throw "whole-SBD amount already included in this employee's wages required"
    if amount < 0 then throw "amount already included in wages must not be negative"
    if text "paidBy" != "employerToProvider" then throw "direct payment by the employer must be established"
    let kind := text "kind"
    if kind == "employeePassage" then
      if !["withinSB", "betweenSBAndAbroad"].contains (text "route") then
        throw "passage must be within Solomon Islands or between Solomon Islands and abroad"
    else if kind != "employeeMedicalServices" then
      throw "only the employee's passage or medical services are handled"
    excluded := excluded + amount
  if excluded > pos wages then throw "total direct costs included in wages exceed represented wages"
  return excluded

private def maintenanceAmount (key : String) (facts : Lean.Json) : Except String Int := do
  let .ok amount := (facts.getObjVal? key).bind Lean.Json.getInt?
    | throw "separate documented whole-SBD amount required"
  if amount < 0 then throw "amount must not be negative"
  if amount == 0 then return 0
  let instrument := ((facts.getObjVal? "instrument").bind Lean.Json.getStr?).toOption.getD ""
  if !["divorceDecree", "judicialSeparationOrder", "maintenanceOrder", "separationDeed", "maintenanceDeed"].contains instrument then
    throw "qualifying decree, judicial order or deed required"
  return amount

private def recordedMaintenance (adult : Lean.Json) : Except String Int :=
  match adult.getObjVal? "sbMaintenanceReceived" with
  | .error _ => .ok 0
  | .ok facts => maintenanceAmount "amountOutsideIncome" facts

private def maintenanceDeduction (slab : Bool) (totalBefore : Int) (ordinaryOnly : Bool)
    (adult : Lean.Json) : Except String (Int × Int) := do
  let .ok facts := adult.getObjVal? "sbMaintenancePaid" | return (0, 1)
  let amount ← maintenanceAmount "amountNotDeducted" facts
  if amount == 0 then return (0, 1)
  if !ordinaryOnly then throw "complete ordinary assessment without separate termination pay required"
  let .ok uncharged := (facts.getObjVal? "otherIncomeNotCharged").bind Lean.Json.getBool?
    | throw "established status of income not charged to tax required"
  if !uncharged then return (amount, 1)
  let .ok numerator := (facts.getObjVal? "totalIncomeBefore").bind Lean.Json.getInt?
    | throw "assessed total income before this deduction required"
  let .ok denominator := (facts.getObjVal? "worldIncome").bind Lean.Json.getInt?
    | throw "assessed world income required"
  if denominator ≤ 0 || numerator < 0 || numerator > denominator then throw "invalid assessed income ratio"
  if numerator != pos totalBefore then throw "assessed total income does not match represented ordinary income"
  if slab && (amount * numerator) % denominator != 0 then
    throw "fractional deduction not computed under the optional slab convention"
  return (amount * numerator, denominator)

private structure TerminationPay where
  grossOutsideWages : Int
  periodIncome : Int
  periodTaxPaid : Int

private def terminationPay (facts : Lean.Json) : Except String (Option TerminationPay) := do
  let amount := fun (key : String) => (facts.getObjVal? key).bind Lean.Json.getInt?
  let .ok gross := amount "grossOutsideWages"
    | throw "separate taxable same-year termination pay outside wages required"
  if gross < 0 then throw "termination pay must not be negative"
  if gross == 0 then return none
  let .ok income := amount "employerPeriodIncome"
    | throw "total employment income paid by the terminating employer during the statutory period required"
  let .ok paid := amount "employerPeriodTaxPaid"
    | throw "actual tax paid on that employment income during the statutory period required"
  if income ≤ 0 then throw "terminating employer period income must be positive"
  if paid < 0 then throw "tax paid in the statutory period must not be negative"
  return some ⟨gross, income, paid⟩

private def personalExemptionDays (slab : Bool) (year : Nat) (facts : Lean.Json) : Except String Int := do
  if year != 2025 && year != 2026 then throw "part-year day count available only for the 2025 and 2026 rule years"
  let textField := fun (key : String) => ((facts.getObjVal? key).bind Lean.Json.getStr?).toOption.getD ""
  if !["becameResident", "nonResidentPresent"].contains (textField "basis") then
    throw "qualifying new-resident or nonresident presence required"
  if !["employment", "business"].contains (textField "purpose") then
    throw "employment or business purpose in Solomon Islands required"
  let .ok days := (facts.getObjVal? "daysPresent").bind Lean.Json.getInt?
    | throw "established whole days present in Solomon Islands required"
  if days ≤ 0 || days > 365 then throw "days present must be between 1 and 365"
  if slab && personalExemption * days % 365 != 0 then
    throw "fractional part-year allowance not computed under the optional slab convention"
  return days

/-- Chargeable income of an individual (employment, business and property income; dividends are taxed with a
    credit under s 36, not modelled), less the personal exemption, at the Fifth Schedule rates. -/
private def person (slab : Bool) (a : Adult) (rent : Int) (forcesPension : Int := 0)
    (exemptionDays : Int := 365) (termination : Option TerminationPay := none)
    (raw : Lean.Json := Lean.Json.null) (ordinaryOnly : Bool := true) : Person :=
  let pension := pos (a.pension - pos forcesPension)
  let receipts := recordedMaintenance raw
  let received := receipts.toOption.getD 0
  let totalBefore := pos a.wages + a.selfEmployment + rent + pension + received
  let paid := maintenanceDeduction slab totalBefore (ordinaryOnly && termination.isNone && receipts.toOption.isSome) raw
  let (deduction, scale) := paid.toOption.getD (0, 1)
  let ci := pos (scale * totalBefore - deduction)
  let yearScale := 365 * scale
  let taxable := pos (365 * ci - personalExemption * exemptionDays * scale)
  let ticks := if slab then slabRate taxable yearScale * taxable else (sched.mapLo (yearScale * ·)).ticks taxable
  let gross := (termination.map (·.grossOutsideWages)).getD 0
  let priorIncome := (termination.map (·.periodIncome)).getD 1
  let priorPaid := (termination.map (·.periodTaxPaid)).getD 0
  let combined := ticks * priorIncome + yearScale * BP * gross * priorPaid
  let denominator := yearScale * BP * priorIncome
  let unread := (match receipts with | .ok _ => [] | .error why => ["s. 3(1)(d) receipt: " ++ why]) ++
    (match paid with | .ok _ => [] | .error why => ["s. 18(3)(d) deduction: " ++ why])
  { chargeable := ci / scale + gross, taxable := taxable / yearScale, tax := divR .down combined denominator,
    taxExact := combined % denominator == 0, maintenanceDeducted := deduction / scale,
    maintenanceReceived := received, maintenanceAffected := received > 0 || deduction > 0, maintenanceUnread := unread }

private def retirementPaymentReported (adult : Lean.Json) : Bool :=
  match adult.getObjVal? "retirementLumpSum" with
  | .ok (.num amount) => amount.mantissa != 0
  | _ => false

private def persons (slab : Bool) (c : Canon) (exemptions : List Int) (terminations : List (Option TerminationPay))
    (costs : List (Except String Int)) : List Person :=
  let adults := arrField c.raw "adults"
  let forcesPension := fun index => intField (adults[index]?.getD Lean.Json.null) "sbForcesDisabilityPension"
  let ordinaryOnly := c.interest == 0 && c.dividends == 0 && c.capitalGains == 0
  let assessed := fun (adult : Adult) (rent : Int) (index : Nat) =>
    let raw := adults[index]?.getD Lean.Json.null
    let hasTermination := (raw.getObjVal? "sbTaxableTerminationPay").toOption.isSome
    let terminationGross := ((raw.getObjVal? "sbTaxableTerminationPay").bind
      (fun facts => (facts.getObjVal? "grossOutsideWages").bind Lean.Json.getInt?)).toOption
    let costsKnown := (costs[index]?.getD (.ok 0)).toOption.isSome
    let onlyOrdinary := ordinaryOnly && costsKnown && !retirementPaymentReported raw &&
      (!hasTermination || terminationGross == some 0)
    person slab adult rent (forcesPension index) (exemptions[index]?.getD 365) (terminations[index]?.join) raw onlyOrdinary
  match c.adults with
  | [a] => [assessed a c.rentalIncome 0]
  | a :: b :: _ => [assessed a (half1 c.rentalIncome) 0, assessed b (half2 c.rentalIncome) 1]
  | [] => []

private structure RetirementExemption where
  amount : Int
  remainder : Int

private def retirementExemption (year : Nat) (adult : Lean.Json) : Option RetirementExemption := do
  let gross ← ((adult.getObjVal? "retirementLumpSum").bind Lean.Json.getInt?).toOption
  let facts ← (adult.getObjVal? "sbRetirementExemption").toOption
  let text := fun key => ((facts.getObjVal? key).bind Lean.Json.getStr?).toOption.getD ""
  let amount := fun key => ((facts.getObjVal? key).bind Lean.Json.getInt?).toOption
  let retirementYear ← ((facts.getObjVal? "retirementYear").bind Lean.Json.getNat?).toOption
  let years ← amount "completedContinuousYears"
  let preceding ← amount "sameEmploymentIncomePriorYear"
  let earlier ← amount "sameEmploymentIncomeSecondPriorYear"
  let approved ← amount "commissionerApprovedExemptAmount"
  let tenths := max 0 (10 - max 0 (15 - years))
  if (year == 2025 || year == 2026) && retirementYear == year && text "sourceCountry" == "SB" &&
      ["bonus", "gratuity", "retiringAllowance"].contains (text "kind") &&
      boolField facts "paidOnFullTimeRetirement" false && boolField facts "reportedOutsideWages" false &&
      !(adult.getObjVal? "sbTaxableTerminationPay").isOk &&
      approved > 0 && approved ≤ gross && years ≥ 0 && preceding ≥ 0 && earlier ≥ 0 &&
      approved * 20 ≤ (preceding + earlier) * tenths then some ⟨approved, gross - approved⟩ else none

private def smallBalanceTax (assessed : Person) (adult : Lean.Json)
    (retirementFullyExempt : Bool) : Option Int := do
  let paid ← ((adult.getObjVal? "sbIncomeTaxPaid").bind Lean.Json.getInt?).toOption
  if (retirementPaymentReported adult && !retirementFullyExempt) || paid < 0 || !assessed.taxExact then none
  else if (assessed.tax - paid).natAbs < 5 then some paid else some assessed.tax

private structure ResidentLeaseYear where
  gross : Int := 0
  rentBeforeSettlement : Int := 0
  finalTax : Int := 0
  isFinal : Bool := false
  certifiedNonfinal : Int := 0
  taxChargedOnRent : Int := 0
  creditNote : String := ""

private structure ResidentLeaseSettlement where
  rentExcluded : Int := 0
  finalGross : Int := 0
  finalTax : Int := 0
  certifiedCredit : Int := 0
  availableCredit : Int := 0
  notes : List String := []

private def leaseNonnegative (facts : Lean.Json) (field : String) : Except String Int := do
  let .ok amount := (facts.getObjVal? field).bind Lean.Json.getInt?
    | throw s!"{field} must be a documented whole-SBD amount"
  if amount < 0 then throw s!"{field} must not be negative"
  return amount

private def assessedResidentLease (year : Nat) (facts : Lean.Json) : Except String ResidentLeaseYear := do
  let text := fun (key : String) => ((facts.getObjVal? key).bind Lean.Json.getStr?).toOption.getD ""
  if ((facts.getObjVal? "incomeYear").bind Lean.Json.getNat?).toOption != some year then
    throw "property receipt year must match the rule year"
  if !boolField facts "residentIndividual" false then throw "Solomon Islands resident individual required"
  if text "propertyState" != "SB" || !["sublease", "landLicence", "landConcession", "landPermission",
       "easement", "otherLandUseRight", "agreementForLandConcession"].contains (text "right") then
    throw "qualifying right over Solomon Islands land required"
  if text "regime" != "ordinary" then throw "only ordinary resident rent withholding handled"
  let gross ← leaseNonnegative facts "gross"
  let expense ← leaseNonnegative facts "expenseAlreadyNetInRent"
  let exempt ← leaseNonnegative facts "exemptGross"
  if expense > gross || exempt != 0 then throw "net property losses and exempt portions not handled"
  if !boolField facts "grossIncludedBeforeWithholding" false then
    throw "represented rent must include this property before withholding, net of the stated expenses only"
  let .ok (.arr paid) := facts.getObjVal? "annualPayments" | throw "complete property-year payment records required"
  let mut total := 0
  let mut tax := 0
  let mut correct := true
  let mut fullyRemitted := true
  for payment in paid do
    if !boolField payment "payerResident" false then throw "resident payer required for each payment"
    let amount ← leaseNonnegative payment "gross"
    let deduction ← leaseNonnegative payment "taxDeducted"
    let remitted ← leaseNonnegative payment "taxRemitted"
    if remitted > deduction || deduction > amount then throw "invalid deduction or remittance amount"
    total := total + amount
    tax := tax + deduction
    correct := correct && deduction * 10 == amount
    fullyRemitted := fullyRemitted && remitted == deduction
  if total != gross then throw "payment gross must reconcile to the full property-year gross"
  let isFinal := correct && fullyRemitted
  let finalTax := if isFinal then tax else 0
  let base : ResidentLeaseYear := { gross, rentBeforeSettlement := gross - expense, finalTax, isFinal }
  if isFinal || tax == 0 then return base
  if !boolField facts "annualCertificatesAttached" false then
    return { base with creditNote := "no final withholding; any non-final credit is not computed without attached annual certificates" }
  if !fullyRemitted then return { base with creditNote := "non-final credit of unremitted deductions not computed" }
  let certified := ((facts.getObjVal? "certifiedTaxDeducted").bind Lean.Json.getInt?).toOption
  if certified != some tax then return { base with creditNote := "certified deduction must match this property's ledger" }
  let assessed := leaseNonnegative facts "taxChargedOnRent"
  match assessed with
  | .ok attributable =>
    if gross == expense && attributable != 0 then
      return { base with creditNote := "positive attributable tax requires positive ordinary net rent" }
    return { base with certifiedNonfinal := tax, taxChargedOnRent := attributable }
  | .error _ => return { base with creditNote := "documented ordinary tax charged on this rent is required for set-off" }

private def residentLeaseSettlement (c : Canon) : ResidentLeaseSettlement :=
  match c.raw.getObjVal? "sbResidentLeaseReceived" with
  | .error _ => {}
  | .ok (.arr properties) =>
    if properties.isEmpty then {} else if c.adults.length != 1 then
      { notes := ["single adult with attributed rent required"] }
    else
      let reference := fun (row : Lean.Json) => ((row.getObjVal? "propertyReference").bind Lean.Json.getStr?).toOption.getD ""
      let records := properties.toList.zipIdx.map fun (row, index) =>
        let key := reference row
        let outcome : Except String ResidentLeaseYear :=
          if key.isEmpty || (properties.toList.filter (fun item => reference item == key)).length != 1 then
            .error "unique property-year reference required" else assessedResidentLease c.year row
        (index, outcome)
      let read := records.filterMap (fun (_, outcome) => outcome.toOption)
      let notes := records.filterMap fun (index, outcome) => match outcome with
        | .error why => some s!"property {index + 1}: {why}"
        | .ok record => if record.creditNote.isEmpty then none else some s!"property {index + 1}: {record.creditNote}"
      let finals := read.filter (·.isFinal)
      if sumInts (read.map (·.rentBeforeSettlement)) > pos c.rentalIncome then
        { notes := notes ++ ["attributed net rent exceeds represented household rent"] }
      else
        { rentExcluded := sumInts (finals.map (·.rentBeforeSettlement))
          finalGross := sumInts (finals.map (·.gross))
          finalTax := sumInts (finals.map (·.finalTax))
          certifiedCredit := sumInts (read.map (·.certifiedNonfinal))
          availableCredit := sumInts (read.map fun record => min record.certifiedNonfinal record.taxChargedOnRent)
          notes := notes }
  | .ok _ => { notes := ["expected a property-year array for an individual landlord"] }

private structure NonresidentLeaseSettlement where
  rentExcluded : Int := 0
  finalGross : Int := 0
  finalTax : Int := 0
  notes : List String := []

private def leaseText (facts : Lean.Json) (key : String) : String :=
  ((facts.getObjVal? key).bind Lean.Json.getStr?).toOption.getD ""

private def assessedNonresidentLease (year : Nat) (allReceipts : List Lean.Json)
    (property : Lean.Json) : Except String NonresidentLeaseSettlement := do
  if ((property.getObjVal? "incomeYear").bind Lean.Json.getNat?).toOption != some year then
    throw "property receipt year must match the rule year"
  if !boolField property "recipientNonresidentUnderSection2" false then throw "nonresident individual required under section 2"
  if ((property.getObjVal? "receivesThroughSbPe").bind Lean.Json.getBool?).toOption != some false then
    throw "established absence of a relevant Solomon Islands permanent establishment required"
  if leaseText property "propertyState" != "SB" || !["sublease", "landLicence", "landConcession", "landPermission",
      "easement", "otherLandUseRight", "agreementForLandConcession"].contains (leaseText property "right") then
    throw "qualifying right over Solomon Islands land required"
  let exempt ← leaseNonnegative property "exemptGross"
  if leaseText property "regime" != "ordinary" || exempt != 0 then throw "ordinary wholly nonexempt lease receipts required"
  if !boolField property "grossIncludedBeforeWithholding" false then
    throw "represented rent must include this property before withholding, net of the stated expenses only"
  let gross ← leaseNonnegative property "gross"
  let expense ← leaseNonnegative property "expenseAlreadyNetInRent"
  if expense > gross then throw "net property losses not handled"
  let .ok (.arr receipts) := property.getObjVal? "annualPayments" | throw "reconciled property-year payment ledger required"
  let mut total := 0
  let mut tax := 0
  for receipt in receipts do
    let reference := leaseText receipt "reference"
    if reference.isEmpty || (allReceipts.filter (fun item => leaseText item "reference" == reference)).length != 1 then
      throw "distinct nonoverlapping receipt reference required"
    let date := leaseText receipt "paymentDate"
    if !TaxKernel.Global.validDate date then throw "actual receipt date required"
    if TaxKernel.Global.dateYear? date != some year then throw "receipt must be in the rule year"
    let amount ← leaseNonnegative receipt "gross"
    let deducted ← leaseNonnegative receipt "taxDeducted"
    let remitted ← leaseNonnegative receipt "taxRemitted"
    if amount == 0 || deducted * 10 != amount || remitted != deducted then
      throw "final tax requires correct whole-SBD deduction and full remittance for each receipt"
    total := total + amount
    tax := tax + remitted
  if total != gross then throw "receipt gross must reconcile to full property-year gross"
  return { rentExcluded := gross - expense, finalGross := gross, finalTax := tax }

private def nonresidentLeaseSettlement (c : Canon) : NonresidentLeaseSettlement :=
  match c.raw.getObjVal? "sbNonresidentLeaseReceived" with
  | .error _ => {}
  | .ok (.arr properties) =>
    if properties.isEmpty then {} else if c.adults.length != 1 then
      { notes := ["single adult with attributed rent required"] }
    else if !(arrField c.raw "sbResidentLeaseReceived").isEmpty then
      { notes := ["resident and nonresident lease evidence cannot be combined"] }
    else
      let rows := properties.toList
      let receipts := rows.flatMap (fun row => (arrField row "annualPayments").toList)
      let records := rows.zipIdx.map fun (row, index) =>
        let key := leaseText row "propertyReference"
        let result : Except String NonresidentLeaseSettlement :=
          if key.isEmpty || (rows.filter (fun item => leaseText item "propertyReference" == key)).length != 1 then
            .error "unique property-year reference required"
          else assessedNonresidentLease c.year receipts row
        (index, result)
      let read := records.filterMap (fun (_, result) => result.toOption)
      let attributed := sumInts (read.map (·.rentExcluded))
      let notes := records.filterMap fun (index, result) => match result with
        | .ok _ => none
        | .error why => some s!"property {index + 1}: {why}"
      if attributed > pos c.rentalIncome then
        { notes := notes ++ ["attributed net rent exceeds represented household rent"] }
      else
        { rentExcluded := attributed
          finalGross := sumInts (read.map (·.finalGross))
          finalTax := sumInts (read.map (·.finalTax))
          notes := notes }
  | .ok _ => { notes := ["expected a property-year array for a separate individual landlord"] }

private def domesticTradeLossAmount (year : Nat) (record : Lean.Json) : Except String Int := do
  let .ok origin := (record.getObjVal? "lossYear").bind Lean.Json.getNat? | throw "loss year required"
  if origin == 0 || origin >= year then throw "loss must arise in a prior year"
  if year - origin > 5 then throw "loss outside the five-year carry-forward window"
  if ((record.getObjVal? "claimYear").bind Lean.Json.getNat?).toOption != some year then
    throw "loss claim must match the rule year"
  if !boolField record "domesticDeductibleLoss" false then throw "established domestic deductible loss required"
  let .ok unused := (record.getObjVal? "remainingLoss").bind Lean.Json.getInt?
    | throw "whole-SBD loss remaining after prior use required"
  if unused < 0 then throw "remaining loss cannot be negative"
  return unused

private def domesticTradeLosses (c : Canon) : List (Except String Int) :=
  (arrField c.raw "adults").toList.zipIdx.flatMap fun (adult, personIndex) =>
    match adult.getObjVal? "sbDomesticTradeLossCarryForward" with
    | .error _ => []
    | .ok (.arr records) => records.toList.zipIdx.map fun (record, index) =>
      let result : Except String Int := do
        let [person] := c.adults | throw "only a single separately represented sole trader handled"
        if c.rentalIncome != 0 || c.interest != 0 || c.dividends != 0 || c.capitalGains != 0 || person.pension != 0 then
          throw "only ordinary domestic trade with or without wages handled"
        let separateAdjustments := ["sbPartYearPresence", "sbTaxableTerminationPay", "sbMaintenanceReceived", "sbMaintenancePaid"]
        if retirementPaymentReported adult || separateAdjustments.any (fun field => (adult.getObjVal? field).isOk) then
          throw "trade losses with separate individual adjustments not handled"
        if ((adult.getObjVal? "sbDomesticTradeProfitBeforeLosses").bind Lean.Json.getInt?).toOption != some person.selfEmployment then
          throw "documented ordinary domestic trade profit must match self-employment before these losses"
        let lossReference (item : Lean.Json) := ((item.getObjVal? "reference").bind Lean.Json.getStr?).toOption.getD "" |>.trimAscii
        let reference := lossReference record
        if reference.isEmpty then throw "distinct loss reference required"
        if (records.toList.filter (fun item => lossReference item == reference)).length != 1 then
          throw "duplicate loss reference"
        domesticTradeLossAmount c.year record
      result.mapError fun why => s!"adult {personIndex + 1}, loss {index + 1}: {why}"
    | .ok _ => [.error s!"adult {personIndex + 1}: sbDomesticTradeLossCarryForward must be an array"]

def out (c : Canon) : Out :=
  let slab := (c.str? "sbReading").getD "graduated" == "slab"
  let adults := arrField c.raw "adults"
  let exemptions := adults.toList.map fun adult => match adult.getObjVal? "sbPartYearPresence" with
    | .ok facts => personalExemptionDays slab c.year facts
    | .error _ => .ok (365 : Int)
  let days := exemptions.map (fun result => result.toOption.getD 365)
  let terminations : List (Except String (Option TerminationPay)) := adults.toList.map fun adult =>
    match adult.getObjVal? "sbTaxableTerminationPay" with
    | .error _ => Except.ok none
    | .ok facts => terminationPay facts
  let pay := terminations.map (fun result => result.toOption.join)
  let costs := c.adults.zipIdx.map fun (adult, index) =>
    employerCostsInWages adult.wages (adults[index]?.getD Lean.Json.null)
  let excluded := costs.map (fun result => result.toOption.getD 0)
  let adjusted := { c with adults := (c.adults.zip excluded).map fun (adult, amount) =>
    { adult with wages := adult.wages - amount } }
  let lease := residentLeaseSettlement c
  let nonresidentLease := nonresidentLeaseSettlement c
  let leaseTax := lease.finalTax + nonresidentLease.finalTax
  let ordinaryRent := adjusted.rentalIncome - lease.rentExcluded - nonresidentLease.rentExcluded
  let losses := domesticTradeLosses c
  let eligibleLoss := sumInts (losses.filterMap Except.toOption)
  let tradeProfit := (c.adults.head?.map (·.selfEmployment)).getD 0
  let lossDeducted := min (pos tradeProfit) eligibleLoss
  let pitAdults := adjusted.adults.map fun adult => { adult with selfEmployment := adult.selfEmployment - lossDeducted }
  let ps := persons slab { adjusted with adults := pitAdults, rentalIncome := ordinaryRent } days pay costs
  let exemptRetirements := adults.toList.zipIdx.map fun (adult, index) =>
    if index < ps.length then retirementExemption c.year adult else none
  let documentedRetirements := exemptRetirements.filterMap id
  let exemptRetirement := sumInts (documentedRetirements.map (·.amount))
  let retirementRemainder := sumInts (documentedRetirements.map (·.remainder))
  let lossNotes := losses.filterMap fun result => match result with
    | .ok _ => none
    | .error why => some ("Income Tax Act (Cap. 123) s. 19 domestic trade loss not modelled (incomplete): " ++ why)
  let firstAdult := adults[0]?.getD Lean.Json.null
  let paidFact := firstAdult.getObjVal? "sbIncomeTaxPaid"
  let knownPaid := (paidFact.bind Lean.Json.getInt?).toOption
  let paidScope := nonresidentLease.finalTax > 0 && paidFact.toOption.isSome &&
    !boolField firstAdult "sbIncomeTaxPaidExcludesNonresidentLease" false
  let paidConflict := lease.availableCredit > 0 && (knownPaid.map fun paid => decide (paid < lease.availableCredit)).getD false
  let terminationGross := sumInts ((pay.take ps.length).filterMap (·.map (·.grossOutsideWages)))
  let partYear := days.any (· != 365)
  let adjustments := ps.zipIdx.map fun (assessed, index) =>
    if ((exemptions[index]?).map (·.toOption.isNone)).getD false ||
        ((terminations[index]?).map (·.toOption.isNone)).getD false ||
        ((costs[index]?).map (·.toOption.isNone)).getD false || !assessed.maintenanceUnread.isEmpty ||
        !lease.notes.isEmpty || !nonresidentLease.notes.isEmpty || !lossNotes.isEmpty || paidConflict || paidScope then none
    else
      let fullyExempt := ((exemptRetirements[index]?).join.map (·.remainder == 0)).getD false
      smallBalanceTax assessed (adults[index]?.getD Lean.Json.null) fullyExempt
  let tax := sumInts ((ps.zip adjustments).map fun (assessed, adjusted) => adjusted.getD assessed.tax)
  let leaseCredit := min (pos tax) lease.availableCredit
  let (npf, npfDetail, npfNotes) := npfHousehold adjusted
  let payroll := (arrField c.raw "adults").any fun adult => (adult.getObjVal? "sbNpfPayrollMonths").toOption.isSome
  let npfBasis := if payroll && (c.int? "sbNpfEmployee").isNone then
    "National Provident Fund: ordinary employee payroll recovery only (Cap. 109 ss. 2, 13 and 15; Second Schedule); whole SBD in employeeSocial, cents in npfPayrollRecoveryCents where computed"
  else "National Provident Fund: 5 cents per complete dollar of monthly wages (Cap. 109 Second Schedule, archived PacLII copy); override with sbNpfEmployee (annual SBD)"
  let unsup :=
    (if c.interest ≠ 0 || c.dividends ≠ 0 then ["interest and dividends: withholding and the s 36 dividend credit not modelled; ignored"] else []) ++
    (if c.capitalGains ≠ 0 then ["capital gains not modelled"] else []) ++
    (if adults.toList.zipIdx.any (fun (adult, index) =>
      retirementPaymentReported adult && (exemptRetirements[index]?).join.isNone) then
      ["separate retirement lump sums (Cap. 123 s. 16 and Third Schedule para. 6(2)) not modelled"] else []) ++
    (if retirementRemainder > 0 then ["tax on retirement payment remainders after documented exemption not modelled"] else []) ++
    (if lossDeducted > 0 then ["business income taxed in chargeable income; deductions other than the evidenced domestic loss not modelled"]
      else if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["business income taxed in chargeable income; deductions not modelled"] else [])
  let partYearNotes := exemptions.zipIdx.filterMap fun (result, index) => match result with
    | .ok _ => none
    | .error why => some s!"Adult {index + 1}: Income Tax Act (Cap. 123) s. 28(2) part-year exemption not modelled: {why}"
  let terminationNotes := terminations.zipIdx.filterMap fun (result, index) => match result with
    | .ok _ => none
    | .error why => some s!"Adult {index + 1}: Income Tax Act (Cap. 123) s. 5(3) termination pay not modelled: {why}"
  let note := "individual assessment; personal exemption 30,080 (s 28); Fifth Schedule 11/23/35/40 % on brackets of the income above the exemption (s 32)"
  let note := if partYear then note ++ "; s 28(2): part-year exemption by days present" else note
  let terminationDetail := if terminationGross > 0 then
    [Out.d "terminationEmploymentIncome" terminationGross,
     Out.dStr "terminationBasis" "Income Tax Act (Cap. 123) s. 5(1)(f), (3) and (5): tax paid over income from the terminating employer in the statutory period; separate from the graduated taxable-income line"] else []
  let retirementDetail := if exemptRetirement > 0 then
    [Out.d "sbExemptRetirementLumpSum" exemptRetirement,
      Out.dStr "sbExemptRetirementBasis" ("Income Tax Act (Cap. 123) s. 16(1) and Third Schedule para. 6(2): " ++
        (if retirementRemainder == 0 then "fully exempt separate retirement payments"
          else "documented exempt portions of separate retirement payments"))] ++
      (if retirementRemainder > 0 then [Out.d "sbUnassessedRetirementRemainder" retirementRemainder] else []) else []
  let maintenanceNotes := ps.zipIdx.flatMap fun (assessed, index) => assessed.maintenanceUnread.map fun why =>
    s!"Adult {index + 1}: Income Tax Act (Cap. 123) maintenance not modelled, {why}"
  let received := sumInts (ps.map Person.maintenanceReceived)
  let deducted := sumInts (ps.map Person.maintenanceDeducted)
  let maintenanceDetail := if !(ps.any Person.maintenanceAffected) then [] else
    [Out.d "maintenanceReceived" received, Out.d "maintenanceDeduction" deducted,
      Out.dStr "maintenanceBasis" "Income Tax Act (Cap. 123) ss. 3(1)(d), 18(3)(d); reported deduction in whole SBD by individual"]
  let employerCostNotes := costs.zipIdx.filterMap fun (result, index) => match result with
    | .ok _ => none
    | .error why => some s!"Adult {index + 1}: Income Tax Act (Cap. 123) s. 5(2)(a)–(b) exclusion not modelled: {why}"
  let costsDetail := if sumInts excluded == 0 then [] else
    [Out.d "employerPaidCostsExcludedFromWages" (sumInts excluded),
     Out.dStr "employerPaidCostsBasis" "Income Tax Act (Cap. 123) s. 5(2)(a)–(b); direct employer payments included in reported wages"]
  let leaseDetail := if lease.finalTax == 0 then [] else
    [Out.d "sbFinalResidentLeaseGross" lease.finalGross, Out.d "sbFinalResidentLeaseTax" lease.finalTax,
      Out.dStr "sbFinalResidentLeaseBasis"
        "Income Tax Act (Cap. 123) s. 40A(1)(d)(iii), (3); s. 37(2)(d) and Seventh Schedule (iv)"]
  let nonresidentLeaseDetail := if nonresidentLease.finalTax == 0 then [] else
    [Out.d "sbFinalNonresidentLeaseGross" nonresidentLease.finalGross,
      Out.d "sbFinalNonresidentLeaseTax" nonresidentLease.finalTax,
      Out.dStr "sbFinalNonresidentLeaseBasis"
        "Income Tax Act (Cap. 123) ss. 38(1), (3)(j), 40A(1)(e), (3); Sixth Schedule (xv); L.N. 15 and 16 of 2018"]
  let ordinaryLeaseDetail := if leaseTax == 0 then [] else [Out.d "sbOrdinaryIncomeTax" (tax - leaseCredit)]
  let lossDetail := if lossDeducted == 0 then [] else
    [Out.d "sbDomesticTradeLossDeducted" lossDeducted,
      Out.dStr "sbDomesticTradeLossBasis" "Income Tax Act (Cap. 123) s. 19(1)-(3): unused eligible domestic trade loss"]
  let creditDetail := if lease.certifiedCredit == 0 then [] else
    [Out.d "sbOrdinaryTaxBeforeLeaseCredit" tax, Out.d "sbResidentLeaseCredit" leaseCredit,
      Out.d "sbResidentLeaseCreditUnapplied" (lease.certifiedCredit - leaseCredit)]
  let leaseUnsupported := lease.notes.map ("Income Tax Act (Cap. 123) s. 40A resident lease settlement (incomplete): " ++ ·) ++
    (if paidConflict then ["Income Tax Act (Cap. 123) s. 32: ordinary paid total is below the supported lease credit"] else [])
  let nonresidentLeaseUnsupported := nonresidentLease.notes.map
    ("Income Tax Act (Cap. 123) s. 40A nonresident lease settlement (incomplete): " ++ ·) ++
    (if paidScope then ["Income Tax Act (Cap. 123) s. 32: ordinary income tax paid must exclude final nonresident lease tax"] else [])
  Out.make c "SB" "SBD" (tax - leaseCredit + leaseTax)
    (employeeSocial := npf)
    (detail := [Out.d "taxableIncome" (sumInts (ps.map Person.taxable)),
      Out.d "chargeableIncome" (sumInts (ps.map (·.chargeable))),
      Out.dStr "reading" (if slab then "slab" else "graduated"),
      Out.dStr "note" note] ++ terminationDetail ++ retirementDetail ++ maintenanceDetail ++ costsDetail ++ npfDetail ++
      leaseDetail ++ nonresidentLeaseDetail ++ ordinaryLeaseDetail ++ creditDetail ++ lossDetail)
    (unsupported := unsup ++ partYearNotes ++ terminationNotes ++ maintenanceNotes ++ employerCostNotes ++ npfNotes ++
      leaseUnsupported ++ nonresidentLeaseUnsupported ++ lossNotes ++ [npfBasis] ++
      (if adjustments.isEmpty || adjustments.any Option.isNone then
        ["the s 32 proviso (a balance under $5 is cancelled) is not applied"] else []))

def country : Country := { code := "SB", name := "Solomon Islands (Income Tax Act Cap. 123)", currency := "SBD", year := "2025", compute := out }

theorem sched_progressive : sched.progressive = true := by decide

/- Graduated: 11 % of 15,000 = 1,650; 23 % of 15,000 = 3,450; 35 % of 30,000 = 10,500. -/
#guard sched.tax Rule.unitDown 15000 = 1650
#guard sched.tax Rule.unitDown 30000 = 5100
#guard sched.tax Rule.unitDown 60000 = 15600
/- The slab reading jumps at each bracket edge: $1 above 15,000 adds 23 % of 15,000 - 11 % of 15,000 = 1,800. -/
#guard slabTax 15000 = 1650 ∧ slabTax 15001 = 3450
#guard slabTax 60001 - slabTax 60000 = 3000
/- NPF: $1,000.50 a month gives 5 x 1,000 cents = $50.00; $19.99 a month gives nothing. -/
#guard npfMonthCents 100050 = 5000 ∧ npfMonthCents 1999 = 0
#guard npfYear 12000 = 600

end SbTax
