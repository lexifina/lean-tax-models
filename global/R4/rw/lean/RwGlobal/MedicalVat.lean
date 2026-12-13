import TaxKernel.Global2
import Std.Time.Date.PlainDate
import R4Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import RwGlobal.FamilyIds

namespace RwGlobal.MedicalVat
open Lean TaxKernel TaxKernel.Global

private def medical (raw : Json) : Bool :=
  TaxKernel.K.«supplyCategory».str raw == "healthService" &&
    ["other", "health"].contains (TaxKernel.K.«good».str raw "other") &&
    !(raw.getObjVal? TaxKernel.K.«hs».name).isOk &&
    ((raw.getObjVal? TaxKernel.K.«sub».name).toOption.all fun value => value.getStr?.toOption == some "") &&
    ((raw.getObjVal? TaxKernel.K.«good».name).toOption.all fun value => value.getStr?.isOk)

private def grain (raw : Json) : Bool :=
  let code := TaxKernel.K.«hs».str raw
  let compatible := (raw.getObjVal? TaxKernel.K.«good».name).toOption.all fun value =>
    value.getStr?.toOption.any fun good => ["food", "other"].contains good
  compatible && ["sub", "supplyCategory"].all (fun key =>
    (raw.getObjVal? key).toOption.all fun value => value.getStr?.toOption == some "") &&
    ["1005.10", "1005.90", "1006.10", "1006.20", "1006.30", "1006.40"].any fun heading =>
      let digits := heading.replace "." ""
      [heading, digits, heading ++ ".00", digits ++ "00"].contains code

private inductive SupplyClass where
  | ordinary | medicalService | cereal
  deriving BEq

private def supplyClass (raw : Json) : SupplyClass :=
  if medical raw then .medicalService else if grain raw then .cereal else .ordinary

private def lines (source : Json) (key : String) (items : List α) : List (α × SupplyClass) :=
  let raw := arrField source key
  items.zipIdx.map fun (item, index) => (item, supplyClass (raw[index]?.getD Json.null))

private def reference (statute : String) : String :=
  statute ++ "; Law 049/2023 art. 8(1)(b)(i), retained by Law 009/2025 art. 1: health and medical services; arts. 9 and 17"

private def authorityFor (statute : String) (medicalService cereal : Bool) : String :=
  let authority := if medicalService then reference statute else statute
  if cereal then authority ++ "; Law 049/2023 art. 8(1)(k), retained by Law 009/2025 art. 1: identified maize and rice grain; arts. 9 and 17" else authority

def basketNote (entity : CanonGlobal) (ordinary : String) : String :=
  let items := lines entity.raw "consumption" entity.consumption
  if items.any (fun item => item.2 == .cereal) then
    "VAT: identified maize and rice grain, health services, books and newspapers are exempt; other exemptions may require additional supply facts"
  else if items.any (fun item => item.2 == .medicalService) then
    "VAT: identified health services, books and newspapers are exempt; other exemptions may require additional supply facts"
  else ordinary

private def basket (vat : Vat) (entity : CanonGlobal) (statute : String) : Charge :=
  let items := lines entity.raw "consumption" entity.consumption
  if items.all (fun item => item.2 == .ordinary) then vat.basketCharge entity.consumption statute else
    charge .vat vat.name (isum (entity.consumption.map (·.amount))) id
      (fun _ => vat.basket (items.filterMap fun (item, exempt) => if exempt == .ordinary then some item else none))
      (eventTag := some .basket) (bearer := .consumer) (statute := authorityFor statute (items.any fun item => item.2 == .medicalService) (items.any fun item => item.2 == .cereal))

private def business (vat : Vat) (entity : CanonGlobal) (statute : String) : Charge :=
  let company := entity.company
  let raw := (entity.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Json.null
  let sales := lines raw "sales" company.sales
  let inputs := lines raw "inputs" company.inputs
  let medicalLines := sales.any (fun item => item.2 == .medicalService) || inputs.any (fun item => item.2 == .medicalService)
  let cerealLines := sales.any (fun item => item.2 == .cereal) || inputs.any (fun item => item.2 == .cereal)
  let registeredSupply := TaxKernel.K.«consumptionTaxRegistered».bool raw && company.sales.any (fun sale => sale.net > 0)
  let below := company.turnover ≤ vat.threshold
  if !medicalLines && !cerealLines && !(registeredSupply && below) then vat.businessCharge company statute else
    let authority := if registeredSupply && below then
      statute ++ "; Law 049/2023 art. 5(1) and Law 020/2023 art. 11: effective VAT registration on supplied goods and services"
      else statute
    let total := isum (company.sales.map (·.net))
    let eligible := isum (sales.filterMap fun (item, exempt) =>
      if item.exported || (exempt == .ordinary && vat.classOf item.good != .exempt) then some item.net else none)
    let share := if total ≤ 0 then BP else divR .up (BP * eligible) total
    let output := vat.outputTax (sales.filterMap fun (item, exempt) => if exempt == .ordinary then some item else none)
    let input := vat.inputTax (inputs.filterMap fun (item, exempt) => if exempt == .ordinary then some item else none)
    charge .vat vat.name total id (fun _ => if below && !registeredSupply then 0 else
      output - divR .down (input * share) BP) (eventTag := some .supplies) (bearer := .consumer)
      (statute := authorityFor authority medicalLines cerealLines)

def family (vat : Vat) (statute : String) : Family :=
  { (R4.vatFamily vat statute) with run := fun _ entity _ =>
      (if entity.consumption.isEmpty then [] else [basket vat entity statute]) ++
      (if entity.entity == .company && !entity.company.sales.isEmpty then [business vat entity statute] else []) }

private def fieldsWithin (record : Json) (keys : List String) : Bool :=
  match record with
  | .obj fields => fields.toList.all fun (key, _) => keys.contains key
  | _ => false

private def supplied (record : Json) (key : String) : Bool :=
  (record.getObjVal? key).toOption.any fun value =>
    ![Json.null, Json.bool false, toJson (0 : Nat), Json.mkObj [], Json.arr #[], Json.str ""].contains value

private def inPeriod (months : List String) (date : String) : Bool :=
  validDate date && months.any (fun month => date.startsWith (month ++ "-"))

private def periodMonths (year : String) (period : Json) : Except String (List String) := do
  let missing := "an ordinary VAT return period without adjustments is not established"
  if (period.getObjVal? TaxKernel.K.«quarter».name).isOk then
    unless fieldsWithin period ["quarter", "filingFrequency", "outputTaxSettled", "filedOn"] &&
        (period.getObjVal? TaxKernel.K.«filingFrequency».name).toOption.all (· == Json.str "quarterly") do throw missing
    let quarter := TaxKernel.K.«quarter».str period
    let months := if quarter == year ++ "-Q1" then ["01", "02", "03"] else if quarter == year ++ "-Q2" then ["04", "05", "06"]
      else if quarter == year ++ "-Q3" then ["07", "08", "09"] else if quarter == year ++ "-Q4" then ["10", "11", "12"] else []
    if months.isEmpty then throw "the declared calendar quarter is not in the dispatched rule year"
    return months.map (fun month => year ++ "-" ++ month)
  unless fieldsWithin period ["month", "filingFrequency", "outputTaxSettled", "filedOn"] && TaxKernel.K.«filingFrequency».str period == "monthly" do throw missing
  let month := TaxKernel.K.«month».str period
  unless month.startsWith (year ++ "-") && validDate (month ++ "-01") do throw "the documented period is not in the dispatched rule year"
  return [month]

private def calendarMonth (key : Nat) : Nat := key / 10000 * 12 + key / 100 % 100

private def ordinaryFilingDay (key : Nat) : Nat :=
  let month := key / 100 % 100
  let fifteenth := Std.Time.PlainDate.ofYearMonthDayClip (.ofNat (key / 10000)) (.clip (Int.ofNat month) (by decide)) 15
  let workday := match fifteenth.weekday with
    | .saturday => 17
    | .sunday => 16
    | _ => 15
  if month != 8 then workday else if fifteenth.weekday == .friday then 18 else workday + 1

private def returnFiling (months : List String) (period : Json) : Except String (Option Nat) := do
  unless (period.getObjVal? TaxKernel.K.«filedOn».name).isOk do return none
  let date := TaxKernel.K.«filedOn».str period
  let lastMonth := dateKey (months.getLast?.getD "" ++ "-01")
  let filed := dateKey date
  unless validDate date && calendarMonth filed == calendarMonth lastMonth + 1 && filed % 100 ≤ ordinaryFilingDay filed do
    throw "the filing date is not established within the ordinary window following this period; delayed or extended returns require separate assessment"
  return some filed

private def heldAtFiling (months : List String) (filed : Option Nat) (invoice : Json) : Except String Bool := do
  unless (invoice.getObjVal? TaxKernel.K.«firstHeldOn».name).isOk || filed.isSome do return true
  let heldDate := TaxKernel.K.«firstHeldOn».str invoice
  unless validDate heldDate do throw "the first-held date of the compliant invoice is missing or invalid"
  let held := dateKey heldDate
  if held < dateKey (TaxKernel.K.«localInvoiceDate».str invoice) then throw "the invoice cannot have been held before it was issued"
  if let some filedKey := filed then
    if held == filedKey then throw "the order on the filing day of receipt and filing is not established"
    return held < filedKey
  if inPeriod months heldDate then return true
  throw "the actual filing date is needed for an invoice first held after the period ended"

private def firstFollowing (months : List String) (filed : Option Nat) (company : Json) (sales : Nat)
    (invoice history : Json) : Except String Unit := do
  unless fieldsWithin history ["period", "consumptionTaxRegistered", "standardDomesticSales", "annualTurnover", "creditTakenOnInvoice", "acquiredOn", "paidOn"] &&
      (history.getObjVal? TaxKernel.K.«consumptionTaxRegistered».name).toOption == some (Json.bool true) do
    throw "the original registered return and its ordinary scope are not established"
  let some originalSales := (history.getObjVal? TaxKernel.K.«standardDomesticSales».name).toOption.bind (·.getNat?.toOption) | throw "original taxable supplies are missing"
  unless originalSales > 0 && (history.getObjVal? TaxKernel.K.«creditTakenOnInvoice».name).toOption == some (toJson (0 : Nat)) do
    throw "positive original taxable supplies and zero previously claimed on this invoice are required"
  let issue := TaxKernel.K.«localInvoiceDate».str invoice
  let year := (issue.take 4).toString
  unless ["2025", "2026"].contains year do throw "the acquisition is outside the supported rule years"
  let .ok period := history.getObjVal? TaxKernel.K.«period».name | throw "the original return period is missing"
  let previous ← periodMonths year period
  let last := calendarMonth (dateKey (previous.getLast?.getD "" ++ "-01"))
  let first := calendarMonth (dateKey (months.head?.getD "" ++ "-01"))
  unless months.length == previous.length && last + 1 == first do
    throw "consecutive periods of the same filing frequency are not established"
  unless inPeriod previous issue && ["acquiredOn", "paidOn"].all (fun key => inPeriod previous (strField history key)) do
    throw "invoice issue, acquisition and payment in the original period are not established"
  if previous.length == 3 then
    let some annual := (history.getObjVal? TaxKernel.K.«annualTurnover».name).toOption.bind (·.getNat?.toOption) | throw "original annual turnover is missing for a quarterly filing"
    unless originalSales ≤ annual && annual ≤ 200000000 do throw "original annual turnover does not support the stated quarter"
    if (months.head?.getD "").startsWith (year ++ "-") then
      unless (company.getObjVal? TaxKernel.K.«turnover».name).toOption == some (toJson annual) && originalSales + sales ≤ annual do
        throw "the same year's annual turnover does not reconcile with both quarterly filings"
  else if (history.getObjVal? TaxKernel.K.«annualTurnover».name).isOk then throw "unexpected annual turnover on the original monthly record"
  let some originalFiled ← returnFiling previous period | throw "the original filing date is missing"
  let some currentFiled := filed | throw "the current filing date is missing"
  let held := TaxKernel.K.«firstHeldOn».str invoice
  unless inPeriod months held && originalFiled < dateKey held && dateKey held < currentFiled do
    throw "first possession after the original filing and during the immediately following period is not established"

private def invoiceCredit (months : List String) (filed : Option Nat) (company : Json) (sales : Nat) (row : Json) : Except String Nat := do
  unless fieldsWithin row ["net", "good", "export", "rwVatPurchase"] && TaxKernel.K.«good».str row == "other" &&
      (row.getObjVal? TaxKernel.K.«export».name).toOption.all (· == Json.bool false) do
    throw "the purchase has a separate supply classification, adjustment or import fact"
  let some net := (row.getObjVal? TaxKernel.K.«net».name).toOption.bind (·.getNat?.toOption) | throw "the local invoice net amount is missing or invalid"
  let .ok invoice := row.getObjVal? TaxKernel.K.«rwVatPurchase».name | throw "a purchase has no invoice and use evidence"
  unless fieldsWithin invoice ["item", "localInvoiceDate", "vatPaid", "use", "firstHeldOn", "priorReturn"] && TaxKernel.K.«item».str invoice == "officePens" do
    throw "only documented ordinary office pens, outside the special article 20(a–c) categories, are assessed here"
  let history := (invoice.getObjVal? TaxKernel.K.«priorReturn».name).toOption
  if let some original := history then firstFollowing months filed company sales invoice original
  else unless inPeriod months (TaxKernel.K.«localInvoiceDate».str invoice) do throw "the local VAT invoice is not established in the same documented period"
  let some paid := (invoice.getObjVal? TaxKernel.K.«vatPaid».name).toOption.bind (·.getNat?.toOption) | throw "the amount of VAT paid is missing or invalid"
  unless 100 * paid == 18 * net do throw "paid invoice VAT does not reconcile exactly to the standard taxable amount"
  if history.isNone then unless ← heldAtFiling months filed invoice do return 0
  match TaxKernel.K.«use».str invoice with
  | "taxableBusiness" => return paid
  | "private" => return 0
  | "inseparableBusinessPersonal" =>
    unless paid * 60 % 100 == 0 do throw s!"the eligible portion is {paid * 60}/100 RWF; whole-franc settlement is not established"
    return paid * 60 / 100
  | _ => throw "exclusive taxable, private or genuinely inseparable use is not established; itemised or exempt activity needs separate attribution"

private structure InvoiceBalance where
  output : Nat
  credit : Nat
  quarterly : Bool
  timed : Bool
  following : Bool
  shiftedFiling : Bool

private def periodBalance (year : String) (company : Json) : Except String InvoiceBalance := do
  unless fieldsWithin company ["turnover", "profit", "sector", "sales", "inputs", "consumptionTaxRegistered", "rwLocalVatPeriod"] do
    throw "other company facts may require adjustments or a separate supply assessment"
  unless (company.getObjVal? TaxKernel.K.«consumptionTaxRegistered».name).toOption == some (Json.bool true) do
    throw "effective VAT registration has not been established"
  let .ok period := company.getObjVal? TaxKernel.K.«rwLocalVatPeriod».name | throw "the domestic VAT return period is missing"
  let months ← periodMonths year period
  let filed ← returnFiling months period
  let isQuarter := (period.getObjVal? TaxKernel.K.«quarter».name).isOk
  let some sales := (company.getObjVal? TaxKernel.K.«sales».name).toOption.bind (·.getArr?.toOption) | throw "the taxable supplies of the period are missing"
  let mut turnover := 0
  for sale in sales do
    unless fieldsWithin sale ["net", "good", "export", "supplyCategory", "date"] &&
        ["other", "clothing"].contains (TaxKernel.K.«good».str sale) && TaxKernel.K.«supplyCategory».str sale == "standardDomestic" &&
        (sale.getObjVal? TaxKernel.K.«export».name).toOption.all (· == Json.bool false) && inPeriod months (TaxKernel.K.«date».str sale) do
      throw "the sale is not an identified domestic standard-rate supply in the same period; exports and exempt/mixed outputs require separate assessment"
    let some net := (sale.getObjVal? TaxKernel.K.«net».name).toOption.bind (·.getNat?.toOption) | throw "the taxable sale amount is missing or invalid"
    unless net * 18 % 100 == 0 do throw "output VAT is not a whole number of francs"
    turnover := turnover + net
  let emptyLedgers := sales.isEmpty && (company.getObjVal? TaxKernel.K.«inputs».name).toOption == some (Json.arr #[]) &&
    (period.getObjVal? TaxKernel.K.«outputTaxSettled».name).toOption.all (·.getBool?.isOk) &&
    (company.getObjVal? TaxKernel.K.«turnover».name).toOption.all (·.getNat?.isOk)
  unless turnover > 0 || emptyLedgers do throw "no positive taxable supplies were established for this period"
  if isQuarter then
    let some annual := (company.getObjVal? TaxKernel.K.«turnover».name).toOption.bind (·.getNat?.toOption) | throw "annual turnover is missing or invalid for the quarterly return"
    if annual > 200000000 then throw "annual turnover exceeds RWF 200,000,000; article 28 requires monthly returns"
    if annual < turnover then throw "reported annual turnover is less than the quarter's documented taxable sales"
  let some purchases := (company.getObjVal? TaxKernel.K.«inputs».name).toOption.bind (·.getArr?.toOption) | throw "the input ledger is missing or malformed"
  let mut credit := 0
  let previous := purchases.filter fun row => ((row.getObjVal? TaxKernel.K.«rwVatPurchase».name).bind (·.getObjVal? TaxKernel.K.«priorReturn».name)).isOk
  if previous.size > 1 then throw "reconciling multiple prior-period invoice records requires separate assessment"
  for purchase in purchases do credit := credit + (← invoiceCredit months filed company turnover purchase)
  let output := turnover * 18 / 100
  let timed := filed.isSome || purchases.any (fun row => ((row.getObjVal? TaxKernel.K.«rwVatPurchase».name).bind (·.getObjVal? TaxKernel.K.«firstHeldOn».name)).isOk)
  let shifted := filed.any (fun date => date % 100 > 15) || previous.any (fun row =>
    ((row.getObjVal? TaxKernel.K.«rwVatPurchase».name).bind (·.getObjVal? TaxKernel.K.«priorReturn».name) |>.bind (·.getObjVal? TaxKernel.K.«period».name)).toOption.any
      (fun original => dateKey (TaxKernel.K.«filedOn».str original) % 100 > 15))
  return ⟨output, credit, isQuarter, timed, !previous.isEmpty, shifted⟩

private def invoiceCase (year : String) (entity : CanonGlobal) : Option (Except String InvoiceBalance) := Id.run do
  unless entity.entity == .company do return none
  let raw := (entity.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Json.null
  unless supplied raw "rwLocalVatPeriod" || (TaxKernel.K.«inputs».arr raw).any (fun row => supplied row "rwVatPurchase") do return none
  return some (periodBalance year raw)

private def inputRoute (year : String) (family : Family) : Family :=
  if (family.id != some RwGlobal.FamilyIds.fam5111ValueAddedTax) then family else
  { family with run := fun args entity prior =>
      let rows := family.run args entity prior
      match invoiceCase year entity with
      | none => rows
      | some (.ok ⟨0, 0, _, _, _, _⟩) => rows ++ [charge .vat "Value Added Tax" 0 id (fun _ => 0)
          (eventTag := some .supplies) (bearer := .consumer)
          (statute := "Law 049/2023 arts. 25(1–2) and 28(1–5): no current output or input VAT on the declared empty ledgers; filing remains required")]
      | some result => rows.filterMap fun row =>
        if row.oecd != .vat || !row.isEvent .supplies then some row else
        match result with
        | .error _ => none
        | .ok ⟨output, credit, isQuarter, timed, following, shifted⟩ => some (charge .vat row.tax row.base id (fun _ => (output : Int)) (credit := min output credit)
            (event := row.event) (record := row.record) (eventTag := row.eventTag) (level := row.level) (bearer := row.bearer)
            (statute := row.statute ++ "; Law 049/2023 arts. 4(b), 17, 19(a), 20(d): documented local invoices; 40% of VAT denied for inseparable business and personal use" ++
              (if isQuarter then "; arts. 2(e), 28(1–4): calendar quarter at annual turnover not exceeding RWF 200,000,000" else "") ++
              (if following then "; art. 17(5)–(6): original document first held in the immediately following VAT period after the original declaration" else if timed then "; art. 17(5): original-period input credit depends on possession of the required document at filing; later entitlement is separate" else "") ++
              (if shifted then "; Law 020/2023 art. 8 and Presidential Order 062/01 arts. 27–28: ordinary deadline on the following working day" else "") ++
              (if credit > output then "; arts. 25 and 26: eligible input covers the current output; surplus is separate from the current charge" else ""))) }

private def inputModel (model : GlobalModel) : GlobalModel :=
  { model with families := model.families.map (inputRoute (toString model.year)), unsupported := fun args entity =>
      model.unsupported args entity ++ (match invoiceCase (toString model.year) entity with
        | some (.error reason) => ["Domestic input VAT: " ++ reason ++ "; net VAT on the company's supplies is not assessed. The amount is not zero by default."]
        | some (.ok ⟨output, credit, _, _, _, _⟩) => if credit > output then
            [s!"Domestic VAT surplus: eligible input VAT {credit} RWF, offset against this period's output {output} RWF, surplus {credit - output} RWF; cash repayment or carry-forward is not assessed."] else []
        | _ => []) }

def datedInputs (model : DatedModel) : DatedModel := { model with base := inputModel model.base, years := model.years.map inputModel }

/-! Exact-value pins (O5D, 13 Dec 2026): Law 049/2023 on VAT art. 28 ("within 15 days after the end of the"
period; held law/fetch/vat2023.txt line 1681-1688), with the model's next-working-day rule (weekend, 15 August). -/
-- provenance: statute (art. 28, 15 days; 15 Jan 2026 is a Thursday): day 15
#guard ordinaryFilingDay 20260115 == 15
-- provenance: statute (art. 28; 15 Mar 2026 is a Sunday, next working day Monday 16)
#guard ordinaryFilingDay 20260315 == 16
-- provenance: statute (art. 28; 15 Nov 2025 is a Saturday, next working day Monday 17)
#guard ordinaryFilingDay 20251115 == 17
-- provenance: statute (art. 28; 15 Aug 2025 is a Friday and a public holiday, next working day Monday 18)
#guard ordinaryFilingDay 20250815 == 18
-- provenance: statute (art. 28; 15 Aug 2026 is a Saturday, then holiday rule: 17 + 1 = 18)
#guard ordinaryFilingDay 20260815 == 18
-- provenance: property (month index = year × 12 + month: 2026 × 12 + 3 = 24,315)
#guard calendarMonth 20260315 == 24315

end RwGlobal.MedicalVat
