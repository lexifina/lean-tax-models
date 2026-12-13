import LsGlobal.Model
import LsGlobal.Y2026.PitLine
import LsGlobal.PrivateInterest
import LsGlobal.Y2026.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead
import LsGlobal.FamilyIds

/-!
# LS: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ls.json` (unchanged rows) by the bulk builder; reviewer R7 row ls 3 (SACU excise 2026) by builder B8. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ls_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same (B): WTO IDB applied tariff notified for 2026 (HS 2022, member C426) read with research_m/idb5.py --year 2026 (cache customs/ |
| 5121 Excise duties (SACU common excise tariff, Schedule 1 Part 2A) | changed (B): SACU common amounts from 25.2.2026 (Y2026/Consumption.lean) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 1 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.

L057 (reviewer D14 2026-12-12): in 1 arm(s) every tax-prefix drop was vacuous and is gone (1 `.replace` wrapper(s) now `.replace (LIST)`): each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.
-/

namespace LsGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((LsGlobal.model.families.filter fun f => ["5123 customs import duties", "5121 Excise duties (SACU common excise tariff, Schedule 1 Part 2A)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding on payments to non-residents", "Company income tax", "Value added tax"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 Excise duties (SACU common excise tariff, Schedule 1 Part 2A)" => .replace ([LsGlobal.Y2026.excise26])
  | "5123 customs import duties" => .same "WTO IDB applied tariff notified for 2026 (HS 2022, member C426) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C426_2026, 112 requests) for the 22 HS6 of customs/packs/ls.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C426): 89 ... (Reviewer R6; builder B7, B)"
  | "5111 Value added tax" =>
    .same "NEEDS25 (reviewer RC1): Budget Speech 2026/27 (18.2.2026, read in full): revenue measures paras 31, 52-53, 70-71 name no change to the VAT rate (15 %) or its exemptions; only electronic VAT filing is expanded; the income tax, tax administration and VAT administration bills are only announced for 20 ... (builder X4, B)"
  | "1200 Company income tax" =>
    .same "NEEDS25 (reviewer RC1): Budget Speech 2026/27 (18.2.2026, read in full): revenue measures paras 31, 52-53, 70-71 name no change to the corporate income tax rate;; NEEDS25 (reviewer RC1): Budget Speech 2026/27 (18.2.2026, read in full): revenue measures paras 31, 52-53, 70-71 name no change to withholding tax rates; the income tax, tax admin ... (builder X4, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) pitEvidence26,
    families := familyYear,
    absent := [{ oecd := .sscEmployer, why := "NEEDS25 (reviewer RC1): Budget Speech 2026/27 (18.2.2026, read in full): revenue measures paras 31, 52-53, 70-71 name no change to employer social security contributions (none levied in the 2025 mode ... (builder X4)" }],
    notes := ["LS 2026: kernel 2.10.0 dated model; family statuses in LsGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .cigarettes) then ["5121 Lesotho 2026 excise: the SACU common amounts from 25.2.2026 (Namibia GN 111 of 2026); Lesotho's own Customs and Excise notice for 2026 not read"] else []) ++ droppedNotes args g ++ (if g.consumption.any (fun item => (item.good == .petrol || item.good == .diesel) && (item.amount > 0 || item.quantity > 0)) then ["The road maintenance levy component of public petrol and diesel pump prices is not modelled separately."] else []) }

def model : GlobalModel := LsGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (LsGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard LsGlobal.model.families.all fun f => (f.name == "5111 Value added tax") == (f.id == some LsGlobal.FamilyIds.fam5111ValueAddedTax)
#guard model.families.all fun f => (f.name == "5111 Value added tax") == (f.id == some LsGlobal.FamilyIds.fam5111ValueAddedTax)
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "5121 Excise duties (SACU common excise tariff, Schedule 1 Part 2A)" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous1 : ∀ f ∈ ([LsGlobal.Y2026.excise26]),
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Withholding on payments to non-residents", "Company income tax", "Value added tax"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous; intro c hc)
  simp only [LsGlobal.Y2026.excise26] at hc
  obtain ⟨r, hr, e⟩ := exciseRuleCharges_tax _ _ _ c hc
  rw [e]; clear hc e; revert r
  simp [LsGlobal.Y2026.accisesD26, LsGlobal.Y2026.upTo26, LsGlobal.Y2026.from26Rule, LsGlobal.Y2026.accises25, LsGlobal.Y2026.accises26, LsGlobal.accises, R4.Exc.toRule, LsGlobal.Y2026.amount26]

end L057D15

end LsGlobal.Y2026

namespace LsGlobal
open TaxKernel TaxKernel.Global

/-- LS with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

def withBranchScope (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args entity =>
      let existing := model.unsupported args entity
      let isBranch := (entity.raw.getObjVal? TaxKernel.K.«entityKind».name).toOption == some (.str "branch")
      if entity.entity == .company && isBranch then
        existing ++ ["For a Lesotho branch of a non-resident company, the additional tax on repatriated income (Income Tax Act, section 111) is not calculated separately. Its base depends on Lesotho tax paid and profit reinvested; treaty limits may apply."]
      else existing }

def withDividendScope (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args entity =>
      let existing := model.unsupported args entity
      if entity.entity == .household && (entity.household.dividends > 0 ||
          entity.incomes.any (fun receipt => receipt.kind == .dividend && receipt.amount > 0)) then
        existing ++ ["The household assessment does not determine the withholding or final tax treatment of dividends received."]
      else if entity.entity == .company && TaxKernel.K.«dividendsPaid».int (entity.raw.getObjValD TaxKernel.K.«company».name) > 0 &&
          PrivateInterest.permitted entity.raw "entityKind" [.str "company", .str "corporation"] &&
          [entity.raw, entity.raw.getObjValD TaxKernel.K.«company».name].all (fun facts =>
            PrivateInterest.permitted facts "resident" [.bool true] &&
            PrivateInterest.permitted facts "residence" [.str "LS"]) then
        existing ++ ["Advance corporation tax on dividends paid and its settlement against the company's annual income tax are not calculated separately."]
      else existing }

inductive RetailFuelRate where
  | ordinary | zero | unresolved
  deriving BEq

def retailFuelRate (item : Spend) (facts : Lean.Json) : RetailFuelRate := Id.run do
  let label := TaxKernel.K.«sub».str facts
  let paraffin := ["illuminatingParaffin", "illuminatingKerosene", "kerosene", "paraffin"].contains label
  if item.amount ≤ 0 || !(item.good == .heatingOil || (item.good == .other && paraffin)) then return .ordinary
  if TaxKernel.K.«good».str facts != item.good.name then return .ordinary
  if !PrivateInterest.permitted facts "country" [.str "LS"] ||
      !PrivateInterest.permitted facts "countryOfSupply" [.str "LS"] ||
      !PrivateInterest.permitted facts "foreign" [.bool false] ||
      !PrivateInterest.permitted facts "imported" [.bool false] then return .ordinary
  if label == "fuelOil" then return .ordinary
  if !paraffin then return .unresolved
  let purpose := TaxKernel.K.«use».str facts
  let mixed := facts.getObjValD TaxKernel.K.«mixed».name
  if mixed == .bool true || purpose == "solvent" then return .ordinary
  if mixed == .bool false && ["cooking", "lighting", "illuminating", "heating"].contains purpose then return .zero
  return .unresolved

def retailFuelItems (entity : CanonGlobal) : List (Spend × RetailFuelRate) :=
  let raw := TaxKernel.K.«consumption».arr entity.raw
  entity.consumption.zipIdx.map fun (item, index) => (item, retailFuelRate item (raw[index]?.getD .null))

def withRetailFuel (model : GlobalModel) : GlobalModel :=
  let adapt := fun (family : Family) =>
    if (family.id != some LsGlobal.FamilyIds.fam5111ValueAddedTax) then family else
    { family with run := fun args entity prior => Id.run do
        let previous := family.run args entity prior
        if entity.entity != .household || ![2025, 2026].contains entity.year then return previous
        let items := retailFuelItems entity
        if items.all (fun entry => entry.2 == .ordinary) then return previous
        let included := (items.filter (fun entry => entry.2 != .unresolved)).map Prod.fst
        let ordinary := (items.filter (fun entry => entry.2 == .ordinary)).map Prod.fst
        return previous.filterMap fun row =>
          if row.oecd != .vat || !row.isEvent .basket then some row
          else if included.isEmpty then none
          else some (charge .vat row.tax (isum (included.map (·.amount))) id (fun _ => vatX.basket ordinary)
            (event := row.event) (eventTag := row.eventTag) (bearer := row.bearer) (level := row.level)
            (statute := row.statute ++ "; VAT Act section 6A(3)(b), inserted by Act 6 of 2003 section 5: unmixed illuminating kerosene intended for cooking, illumination or heating")) }
  { model with families := model.families.map adapt, unsupported := fun args entity =>
      let existing := model.unsupported args entity
      if entity.entity == .household && [2025, 2026].contains entity.year &&
          (retailFuelItems entity).any (fun entry => entry.2 == .unresolved) then
        existing ++ ["Retail fuel spending with an unidentified product, use or mixture is excluded from basket VAT."]
      else existing }

structure VendorFuelAssessment where
  hasKerosene : Bool := false
  statusInvariant : Bool := false
  stated : Int := 0
  active : Bool := false
  amount : Option Int := none
  notes : List String := []

def fuelOriginalRecord (record : Lean.Json) : Bool :=
  PrivateInterest.permitted record "transactionType" [.str "supply", .str "sale"] &&
  ["type", "documentType"].all (fun key => PrivateInterest.permitted record key [.str "invoice", .str "taxInvoice"]) &&
  PrivateInterest.permitted record "status" [.str "issued", .str "final", .str "paid"] &&
  ["proForma", "cancelled", "returned", "adjusted", "corrected", "repaid", "creditNote", "debitNote", "adjustment"].all
    (fun key => PrivateInterest.permitted record key [.bool false])

def fuelSaleAmountsAgree (record : Lean.Json) (net tax : Int) : Bool :=
  [record, record.getObjValD TaxKernel.K.«invoice».name].all fun item =>
    PrivateInterest.permitted item "vatAmount" [Lean.toJson tax] &&
    PrivateInterest.permitted item "net" [Lean.toJson net] &&
    PrivateInterest.permitted item "gross" [Lean.toJson (net + tax)]

def fuelStatedTax (record : Lean.Json) (net : Int) : Int := Id.run do
  let invoice := record.getObjValD TaxKernel.K.«invoice».name
  let some tax := (invoice.getObjValD TaxKernel.K.«vatAmount».name).getInt?.toOption | return 0
  if tax > 0 && record.getObjValD TaxKernel.K.«proofRetained».name == .bool true &&
      fuelOriginalRecord record && fuelOriginalRecord invoice && fuelSaleAmountsAgree record net tax then return tax
  return 0

def fuelDateInYear (record : Lean.Json) (key : String) (year : Nat) : Bool := Id.run do
  let .ok date := record.getObjVal? key | return true
  let .ok text := date.getStr? | return false
  let [years, months, days] := text.splitOn "-" | return false
  let some stamp := years.toNat? | return false
  let some month := months.toNat? | return false
  let some day := days.toNat? | return false
  let february := if stamp % 4 == 0 && (stamp % 100 != 0 || stamp % 400 == 0) then 29 else 28
  let length := if month == 2 then february else if [4, 6, 9, 11].contains month then 30 else 31
  return years.length == 4 && months.length == 2 && days.length == 2 && 0 < day && day ≤ length &&
    ((stamp == year && 4 ≤ month && month ≤ 12) || (stamp == year + 1 && 1 ≤ month && month ≤ 3))

def fuelRecordInPeriod (record : Lean.Json) (year : Nat) : Bool :=
  [record, record.getObjValD TaxKernel.K.«invoice».name].all fun part => fuelOriginalRecord part &&
    ["issued", "delivered", "paidDate", "dateOfSupply"].all (fun key => fuelDateInYear part key year)

def fuelInvoiceKeys (record : Lean.Json) : List Lean.Json :=
  let invoice := record.getObjValD TaxKernel.K.«invoice».name
  ((["id", "number", "invoiceNumber"].filterMap fun key => (invoice.getObjVal? key).toOption) ++
    (record.getObjVal? TaxKernel.K.«invoiceNumber».name).toOption.toList).eraseDups

def motorFuelStated (sale : Supply) (record : Lean.Json) : Option Int := do
  guard (sale.net > 0 && (sale.good == .petrol || sale.good == .diesel))
  guard (TaxKernel.K.«good».str record == sale.good.name)
  let tax ← ((record.getObjValD TaxKernel.K.«invoice».name).getObjValD TaxKernel.K.«vatAmount».name).getInt?.toOption
  guard (tax ≥ 0)
  return tax

def motorFuelDomestic (sale : Supply) (record : Lean.Json) : Bool :=
  !sale.exported && ["country", "countryOfSupply"].all (fun key => PrivateInterest.permitted record key [.str "LS"]) &&
  ["export", "exported", "isExport", "foreign", "imported", "exempt", "zeroRated"].all
    (fun key => PrivateInterest.permitted record key [.bool false])

def motorFuelInvoiceTax (sale : Supply) (record : Lean.Json) : Option Int :=
  if motorFuelDomestic sale record then motorFuelStated sale record else none

def motorFuelInvoiceExcess (sale : Supply) (record : Lean.Json) : Int :=
  match motorFuelInvoiceTax sale record with
  | some tax => if tax * 10000 > sale.net * vatX.rateOf sale.good then max 0 (tax - vatX.outputTax [sale]) else 0
  | none => 0

def vendorFuelClass (supply : Supply) (facts : Lean.Json) (sale : Bool) : RetailFuelRate := Id.run do
  if sale && supply.exported then return .ordinary
  let product := retailFuelRate {good := supply.good, amount := supply.net.natAbs} facts
  if product == .ordinary || supply.net == 0 then return .ordinary
  if supply.net < 0 || (!sale && supply.exported) then return .unresolved
  if product == .zero && sale && fuelStatedTax facts supply.net > 0 then return .zero
  if product == .zero && (!(PrivateInterest.permitted facts "vatAmount" [Lean.toJson (0 : Int)]) ||
      !(PrivateInterest.permitted (facts.getObjValD TaxKernel.K.«invoice».name) "vatAmount" [Lean.toJson (0 : Int)]) ||
      (sale && !(PrivateInterest.permitted facts "proofRetained" [.bool true]))) then return .unresolved
  return product

def vendorFuelAssessment (entity : CanonGlobal) : VendorFuelAssessment := Id.run do
  if entity.entity != .company || ![2025, 2026].contains entity.year then return {}
  let company := entity.company
  let facts := entity.raw.getObjValD TaxKernel.K.«company».name
  let entries := fun (key : String) (lines : List Supply) (sale : Bool) =>
    let raw := arrField facts key
    lines.zipIdx.map fun (supply, index) => (supply, vendorFuelClass supply (raw[index]?.getD .null) sale)
  let sales := entries "sales" company.sales true
  let inputs := entries "inputs" company.inputs false
  let rawSales := TaxKernel.K.«sales».arr facts
  if sales.zipIdx.any (fun (entry, index) =>
      let record := rawSales[index]?.getD .null
      (motorFuelStated entry.1 record).getD 0 > 0 && !motorFuelDomestic entry.1 record) then
    return {active := true, notes := ["Net seller VAT is not determined: a motor fuel invoice states positive tax but domestic ordinary supply terms are not established."]}
  let motorStatements := sales.zipIdx.map fun (entry, index) => motorFuelInvoiceTax entry.1 (rawSales[index]?.getD .null)
  if facts.getObjValD TaxKernel.K.«vatRegistered».name != .bool true && motorStatements.any (fun amount => amount.isSome) then
    let keys := rawSales.toList.flatMap fuelInvoiceKeys
    let established := sales.zipIdx.all fun (entry, index) => Id.run do
      let record := rawSales[index]?.getD .null
      let some tax := motorFuelInvoiceTax entry.1 record | return false
      return tax * 10000 ≥ entry.1.net * vatX.rateOf entry.1.good && fuelRecordInPeriod record entity.year &&
        fuelSaleAmountsAgree record entry.1.net tax
    if established && rawSales.size == sales.length && PrivateInterest.permitted facts "inputs" [.arr #[]] &&
        company.turnover == isum (company.sales.map (·.net)) && keys.eraseDups == keys && fuelOriginalRecord facts &&
        PrivateInterest.permitted facts "vatRegistered" [.bool false] && PrivateInterest.permitted facts "vatAccountingMethod" [.str "invoice"] then
      let note := "On these original motor fuel sales the stated VAT is payable whether or not the supplier is treated as a vendor (VAT Act sections 17(12) and 86(4)–(5)). Registration, due date and purchaser credit are not determined."
      return {active := true, statusInvariant := true, amount := some (isum (motorStatements.filterMap id)), notes := [note]}
    return {active := true, notes := ["Net seller VAT is not determined: the motor fuel invoices, credits and registration history do not establish one liability under VAT Act sections 17(12) and 86(4)–(5)."]}
  let motorExcess := isum (sales.zipIdx.map fun (entry, index) => motorFuelInvoiceExcess entry.1 (rawSales[index]?.getD .null))
  let ratedOnly := (sales ++ inputs).all (fun entry => entry.2 == .ordinary)
  if ratedOnly && motorExcess == 0 then return {}
  if company.sales.isEmpty || company.turnover ≤ vatX.threshold ||
      !(PrivateInterest.permitted facts "vatRegistered" [.bool true]) then
    return {active := true, notes := ["Net vendor VAT is not determined from these fuel records: the sales or registered trading period are not established."]}
  let salesAtOtherRates := (sales.filter (fun entry => entry.2 == .ordinary && entry.1.net > 0)).map Prod.fst
  let stated := isum (sales.zipIdx.map fun (entry, index) =>
    if entry.2 == .zero then fuelStatedTax (rawSales[index]?.getD .null) entry.1.net else 0)
  if stated + motorExcess > 0 then
    let keys := rawSales.toList.flatMap fuelInvoiceKeys
    let originals := (rawSales ++ TaxKernel.K.«inputs».arr facts).all (fun record => fuelRecordInPeriod record entity.year)
    let otherAmounts := sales.zipIdx.all fun (entry, index) =>
      let record := rawSales[index]?.getD .null
      let invoiceTax := (motorFuelInvoiceTax entry.1 record).getD (vatX.outputTax [entry.1])
      entry.2 != .ordinary || fuelSaleAmountsAgree record entry.1.net invoiceTax
    if facts.getObjValD TaxKernel.K.«vatRegistered».name != .bool true || rawSales.size != sales.length ||
        (TaxKernel.K.«inputs».arr facts).size != inputs.length || keys.eraseDups != keys || !originals || !otherAmounts ||
        !fuelOriginalRecord facts || !PrivateInterest.permitted facts "vatAccountingMethod" [.str "invoice"] then
      return {active := true, notes := ["Net vendor VAT is not determined: registration, original sales amounts, period or adjustments for the reported invoices are unresolved."]}
  let output := vatX.outputTax salesAtOtherRates + stated + motorExcess
  if (sales ++ inputs).any (fun entry => entry.2 == .unresolved || entry.1.net < 0) then
    return {active := true, notes := [s!"Net vendor VAT is not determined: a material fuel classification, invoice amount, supporting record or adjustment is unresolved. Output VAT on the other identified positive supplies is M{output}, not a net settlement."]}
  if company.turnover != isum (company.sales.map (·.net)) then
    return {active := true, notes := ["Net vendor VAT is not determined: reported net sales do not reconcile with turnover for this fuel assessment."]}
  let retention := if sales.any (fun entry => entry.2 == .zero) then
    ["The zero rate on the reported kerosene sale requires the vendor to retain acceptable documentary proof under VAT Act section 6A(5)."] else []
  let retention := retention ++ (if stated > 0 then [s!"The reported seller VAT includes M{stated} stated on original kerosene invoices in excess of the zero rate, subject to VAT Act sections 86(5) and 15. This amount does not establish the purchaser’s input credit."] else [])
  let retention := retention ++ (if motorExcess > 0 then [s!"Seller VAT includes M{motorExcess} above the ordinary charge on the reported domestic motor fuel invoices under VAT Act section 86(5), subject to section 15. No purchaser credit is inferred."] else [])
  let rawInputs := TaxKernel.K.«inputs».arr facts
  if inputs.zipIdx.any (fun (entry, index) =>
      let record := rawInputs[index]?.getD .null
      entry.2 == .ordinary && entry.1.net > 0 && (vatX.rateOf entry.1.good > 0 ||
        !PrivateInterest.permitted record "vatAmount" [Lean.toJson (0 : Int)] ||
        !PrivateInterest.permitted (record.getObjValD TaxKernel.K.«invoice».name) "vatAmount" [Lean.toJson (0 : Int)])) then
    return {active := true, notes := retention ++ [s!"Output VAT on reported supplies is M{output}; net vendor VAT is not determined without the amount and period of the other input tax credit."]}
  let basis := if facts.getObjValD TaxKernel.K.«vatRegistered».name == .bool true then [] else
    ["The reported supply balance is calculated for a registered vendor; turnover alone does not establish registration."]
  return {active := true, amount := some output, stated := stated + motorExcess, hasKerosene := !ratedOnly, notes := retention ++ basis}

def withVendorFuel (model : GlobalModel) : GlobalModel :=
  let adapt := fun (family : Family) =>
    if (family.id != some LsGlobal.FamilyIds.fam5111ValueAddedTax) then family else
    {family with run := fun args entity prior => Id.run do
      let rows := family.run args entity prior
      let result := vendorFuelAssessment entity
      if !result.active then return rows
      return rows.filterMap fun row =>
        if row.oecd != .vat || !row.isEvent .supplies then some row else
        result.amount.map fun due => charge .vat row.tax row.base id (fun _ => due)
          (event := row.event) (eventTag := row.eventTag) (level := row.level) (bearer := row.bearer)
          (statute := row.statute ++ (if result.hasKerosene then "; VAT Act sections 6A(3)(b), 6A(5) and 23: domestic zero-rated kerosene supplies and input tax payable or paid" else "") ++ (if result.statusInvariant then "; VAT Act sections 17(12), 19(1), 86(4) and 86(5): tax stated on the reported fuel sales" else "") ++ (if result.stated > 0 then "; VAT Act section 86(5), subject to section 15: tax stated on a taxable supply" else ""))}
  {model with families := model.families.map adapt, unsupported := fun args entity =>
    model.unsupported args entity ++ (vendorFuelAssessment entity).notes}

def vendorBalanceNotice : String :=
  "The negative vendor VAT balance is not a cash refund or an income-tax offset. The annual supplies line does not determine the timing or amount settled under VAT Act sections 20(2) and 46."

def withVendorBalanceNotice (model : GlobalModel) : GlobalModel :=
  {model with unsupported := fun args entity => Id.run do
    let existing := model.unsupported args entity
    if entity.entity != .company || ![2025, 2026].contains entity.year || entity.company.sales.isEmpty then return existing
    let negative := model.families.any fun family =>
      (family.id == some LsGlobal.FamilyIds.fam5111ValueAddedTax) && (family.run args entity []).any fun row =>
        row.oecd == .vat && row.isEvent .supplies && row.due < 0
    return if negative then existing ++ [vendorBalanceNotice] else existing}

structure PeriodicVat where
  active : Bool := false
  totals : Option (Int × Int) := none
  note : String := ""

def periodicUtility (record : Lean.Json) : Bool :=
  ["electricity", "communication"].contains (TaxKernel.K.«good».str record) &&
    TaxKernel.K.«supplyBasis».str (record.getObjValD TaxKernel.K.«agreement».name) == "continuous"

def utilityDate (record : Lean.Json) (key : String) : Option Nat := do
  let text ← (record.getObjValD key).getStr?.toOption
  let stamp ← (text.replace "-" "").toNat?
  let year := stamp / 10000
  guard (year > 0 && (fuelDateInYear record key year || fuelDateInYear record key (year - 1)))
  return stamp

def utilityReceiptPoint (invoice : Lean.Json) : Option Nat := do
  let due ← utilityDate invoice "dueDate"
  match invoice.getObjVal? TaxKernel.K.«receivedDate».name with
  | .ok _ =>
    let received ← utilityDate invoice "receivedDate"
    guard (PrivateInterest.permitted invoice "paymentStatus" [.str "paid", .str "received"])
    return min due received
  | .error _ =>
    guard (TaxKernel.K.«paymentStatus».str invoice == "unpaid" && (invoice.getObjVal? TaxKernel.K.«paidDate».name).isOk == false)
    return due

def utilityInvoicePart (sale : Supply) (record : Lean.Json) (year : Nat) : Option (Int × Int) := do
  let invoice := record.getObjValD TaxKernel.K.«invoice».name
  guard (sale.net > 0 && TaxKernel.K.«good».str record == sale.good.name && motorFuelDomestic sale record &&
    fuelOriginalRecord record && fuelOriginalRecord invoice)
  let ordinary := vatX.outputTax [sale]
  if !periodicUtility record then
    guard ((sale.good == .other || sale.good == .petrol || sale.good == .diesel) && (record.getObjVal? TaxKernel.K.«sub».name).isOk == false &&
      (record.getObjVal? TaxKernel.K.«agreement».name).isOk == false && fuelRecordInPeriod record year &&
      fuelSaleAmountsAgree record sale.net ordinary)
    return (sale.net, ordinary)
  guard ((sale.good == .electricity && PrivateInterest.permitted record "sub" [.str "meteredElectricity"]) ||
    (sale.good == .communication && ["fixedLineCalls", "telephoneCalls", "mobileVoiceCalls"].contains (TaxKernel.K.«sub».str record)))
  guard (["weekly", "monthly", "quarterly", "annually"].contains (TaxKernel.K.«paymentFrequency».str (record.getObjValD TaxKernel.K.«agreement».name)))
  guard ([record, invoice].all fun item => PrivateInterest.permitted item "partialPayment" [.bool false] &&
    PrivateInterest.permitted item "payments" [.arr #[]] && PrivateInterest.permitted item "deposit" [.bool false])
  guard (["issued", "dueDate", "receivedDate", "paidDate", "paymentStatus", "receivedAmount"].all fun key =>
    PrivateInterest.permitted record key [invoice.getObjValD key])
  if let .ok period := invoice.getObjVal? TaxKernel.K.«billingPeriod».name then
    let start ← utilityDate period "start"
    let finish ← utilityDate period "end"
    guard (start ≤ finish)
  let issued ← utilityDate invoice "issued"
  let due ← utilityDate invoice "dueDate"
  let stated ← match invoice.getObjVal? TaxKernel.K.«vatAmount».name with
    | .ok value => value.getInt?.toOption
    | .error _ => some ordinary
  let acknowledged := (invoice.getObjVal? TaxKernel.K.«receivedDate».name).isOk
  let unpaid := TaxKernel.K.«paymentStatus».str invoice == "unpaid"
  guard (stated ≥ 0 && fuelSaleAmountsAgree record sale.net stated &&
    PrivateInterest.permitted invoice "paymentStatus" [.str "unpaid", .str "paid", .str "received"] &&
    (!unpaid || (!acknowledged && (invoice.getObjVal? TaxKernel.K.«paidDate».name).isOk == false)) &&
    PrivateInterest.permitted invoice "receivedAmount" [Lean.toJson (if acknowledged then sale.net + stated else 0)])
  if (invoice.getObjVal? TaxKernel.K.«paidDate».name).isOk then guard ((utilityDate invoice "paidDate").isSome)
  let first := year * 10000 + 401
  let next := (year + 1) * 10000 + 401
  let newStatement := stated > ordinary && first ≤ issued && issued < next
  if due < first && !acknowledged then
    guard (!newStatement)
    return (0, 0)
  let point ← utilityReceiptPoint invoice
  guard (!(point < first && newStatement))
  if point < first || point ≥ next then return (0, 0)
  guard (stated ≤ ordinary || issued < next)
  return (sale.net, max ordinary stated)

def periodicVat (entity : CanonGlobal) : PeriodicVat := Id.run do
  if entity.entity != .company || ![2025, 2026].contains entity.year then return {}
  let company := entity.company
  let facts := entity.raw.getObjValD TaxKernel.K.«company».name
  let rawSales := TaxKernel.K.«sales».arr facts
  if !rawSales.any periodicUtility then return {}
  let unknown : PeriodicVat := {active := true, note := "Net seller VAT is not determined from the recurring bills: the domestic supply, payment terms, receipt, registration, other credits or original invoice amounts are not established."}
  let keys := rawSales.toList.flatMap fuelInvoiceKeys
  if facts.getObjValD TaxKernel.K.«vatRegistered».name != .bool true || !fuelOriginalRecord facts ||
      !PrivateInterest.permitted facts "vatAccountingMethod" [.str "invoice"] ||
      rawSales.size != company.sales.length ||
      keys.eraseDups != keys || company.turnover != isum (company.sales.map (·.net)) then return unknown
  let parts := company.sales.zipIdx.map fun (sale, index) => utilityInvoicePart sale (rawSales[index]?.getD .null) entity.year
  let identified := isum ((parts.filterMap id).map Prod.snd)
  let incomplete := if identified > 0 then {unknown with note := unknown.note ++ s!" Output VAT on separately identified in-period supplies is M{identified}, not a net settlement."} else unknown
  if !PrivateInterest.permitted facts "inputs" [.arr #[]] then return incomplete
  let some values := parts.mapM id | return incomplete
  return {active := true, totals := some (isum (values.map Prod.fst), isum (values.map Prod.snd)), note := "Recurring supplies under an agreement for periodic payments are included when payment is due or received, whichever occurs first (VAT Act section 9(4)(b)). Invoice issue alone does not fix the period or a purchaser credit."}

def withPeriodicVat (model : GlobalModel) : GlobalModel :=
  let adapt := fun (family : Family) =>
    if (family.id != some LsGlobal.FamilyIds.fam5111ValueAddedTax) then family else
    {family with run := fun args entity prior => Id.run do
      let rows := family.run args entity prior
      let result := periodicVat entity
      if !result.active then return rows
      return rows.filterMap fun row =>
        if row.oecd != .vat || !row.isEvent .supplies then some row else
        result.totals.map fun (net, due) => charge .vat row.tax net id (fun _ => due)
          (event := row.event) (eventTag := row.eventTag) (level := row.level) (bearer := row.bearer)
          (statute := row.statute ++ "; VAT Act sections 9(4)(b), 20(1),(3) and 86(5), subject to section 15: successive supplies, invoice-method output and VAT stated as charged")}
  {model with families := model.families.map adapt, unsupported := fun args entity =>
    let result := periodicVat entity
    model.unsupported args entity ++ (if result.active then [result.note] else [])}

def withTerminalPaymentScope (model : GlobalModel) : GlobalModel :=
  {model with unsupported := fun args entity =>
    let existing := model.unsupported args entity
    if entity.entity == .household && PrivateInterest.permitted entity.raw "entity" [.str "household"] &&
        (TaxKernel.K.«adults».arr entity.household.raw).any (fun adult =>
          ((adult.getObjValD TaxKernel.K.«terminationPayment».name).getInt?.toOption.getD 0) > 0) then
      existing ++ ["The separate termination payment has not been assessed. Amounts already reported as wages or pension are not added again. Its taxable part depends on the payment breakdown, basic salary over the contract and any applicable fund treatment."]
    else existing}

def withFundDistributionScope (model : GlobalModel) : GlobalModel :=
  {model with unsupported := fun args entity =>
    let existing := model.unsupported args entity
    let reported := (TaxKernel.K.«adults».arr entity.household.raw).any fun adult =>
      ["retirementLumpSum", "pensionLumpSum"].any fun key =>
        ((adult.getObjValD key).getInt?.toOption.getD 0) > 0
    if entity.entity == .household && PrivateInterest.permitted entity.raw "entity" [.str "household"] && reported then
      existing ++ ["The separately reported retirement-fund lump sum has not been assessed. Its treatment depends on the fund, recipient and any election, transfer or annuity purchase. Amounts reported as ordinary pension income are not added again."]
    else existing}

def withLandPurchaseScope (model : GlobalModel) : GlobalModel :=
  {model with unsupported := fun args entity =>
    let existing := model.unsupported args entity
    let relevant := (TaxKernel.K.«purchases».arr entity.raw).any fun record =>
      let purchase := parsePurchase record
      purchase.kind.isRealEstate && (purchase.price > 0 || purchase.assessed > 0) &&
        ["situs", "assetCountry", "country"].all fun key =>
          match record.getObjVal? key with
          | .error _ => true
          | .ok (.str location) => ["", "LS"].contains location.toUpper
          | _ => false
    if relevant then
      existing ++ ["For land in Lesotho, this purchase calculation does not include any stamp duty or transfer duty payable on the transfer document. Registration fees are separate."]
    else existing}

def branchDated : DatedModel :=
  let decorate := fun model => withLandPurchaseScope <| withFundDistributionScope <| withTerminalPaymentScope (withVendorBalanceNotice (withPeriodicVat (withVendorFuel (withRetailFuel (withDividendScope (PrivateInterest.wrap (withBranchScope model)))))))
  { dated with base := decorate dated.base, years := dated.years.map decorate }

end LsGlobal
