import TdGlobal.Consumption
import TdGlobal.EventYear
import TdGlobal.InvoiceMentions
import TdGlobal.PurchaseExpense
import R4Common
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.VatSettlement
open Lean TaxKernel TaxKernel.Global

private def hasInputs (g : CanonGlobal) := g.entity == .company && g.company.inputs.any (·.net != 0)

private def missingAttestation (g : CanonGlobal) := hasInputs g && ((R4.companyJson g).getObjVal? TaxKernel.K.«nifAttested».name).toOption == some (.bool false)

private def cashExclusions (g : CanonGlobal) : Except String (List Nat) := do
  if g.entity != .company then return []
  let company := R4.companyJson g
  let rows := TaxKernel.K.«inputs».arr company
  let field := fun (row : Json) key => (row.getObjVal? key).toOption
  let active := rows.toList.zipIdx.filter fun (row, _) => TaxKernel.K.«net».int row != 0
  let relevant := fun (row : Json) => (field row TaxKernel.K.«invoicePayment».name).any (fun value => value != .str "paidByBank" && value != .str "unpaid")
  if !active.any (fun (row, _) => relevant row) then return []
  let ref := fun (row : Json) => (TaxKernel.K.«invoiceRef».str row).trimAscii.toString
  if rows.size != g.company.inputs.length || active.any (fun (row, _) => (ref row).isEmpty && (active.length > 1 || (field row TaxKernel.K.«invoiceRef».name).isSome)) then
    throw "purchase lines cannot be assigned to invoices"
  let year := ((lineDate? g).bind dateYear?).getD g.year
  let mut denied := []
  for document in (active.filterMap fun (row, _) => if relevant row then some (ref row) else none).eraseDups do
    let group := active.filter fun (row, _) => ref row == document
    let facts := fun key => (group.filterMap fun (row, _) => field row key).eraseDups
    let unique := fun key => (facts key).length ≤ 1
    unless ["invoicePayment", "invoiceTotalExVat", "invoiceComplete", "invoiceNumber", "supplierId", "invoiceIssueDate", "paymentDate"].all (fun key => decide (unique key)) do
      throw "conflicting invoice identity, amount or settlement facts"
    if let some number := (facts "invoiceNumber").head? then
      let supplier := (facts "supplierId").head?
      if active.any (fun (peer, _) => ref peer != document && field peer TaxKernel.K.«invoiceNumber».name == some number &&
          (supplier.isNone || (field peer TaxKernel.K.«supplierId».name).isNone || field peer TaxKernel.K.«supplierId».name == supplier)) then
        throw "the same printed invoice may have multiple ledger references"
    let payment := (facts "invoicePayment").head?.bind (·.getStr?.toOption)
    unless payment.any (["paidInCash", "mixed", "partPaid", "unknown"].contains ·) do throw "invalid invoice payment status"
    let amounts ← group.mapM fun (row, _) => do
      let some net := (field row TaxKernel.K.«net».name).bind (·.getNat?.toOption) | throw "purchase corrections require separate assessment"
      if !["invoiceNumber", "supplierId"].all (fun key => (field row key).all (fun value => value.getStr?.toOption.any (fun text => !text.trimAscii.isEmpty))) then
        throw "invoice or issuer identifier not established"
      if EventYear.ofRow year row != some year || !(field row TaxKernel.K.«year».name).all (· == toJson year) ||
          !["currency", "invoiceCurrency"].all (fun key => (field row key).all (· == .str "XAF")) ||
          !["imported", "export", "reverseCharge", "invoiceCorrected"].all (fun key => (field row key).all (· == .bool false)) ||
          (field row TaxKernel.K.«customsProcedure».name).isSome || !(field row TaxKernel.K.«transactionKind».name).all (· == .str "domesticSale") ||
          !(field row TaxKernel.K.«buyerVatRegistered».name).all (· == .bool true) ||
          !["supplierCountry", "supplyCountry", "saleCountry", "destinationCountry"].all (fun key => (field row key).all (fun value => value.getStr?.toOption.any (·.toUpper == "TD"))) then
        throw "domestic XAF purchase, year, registration or correction facts unresolved"
      return net
    if !(field company TaxKernel.K.«currency».name).all (· == .str "XAF") || !(field g.raw TaxKernel.K.«currency».name).all (· == .str "XAF") ||
        !(field company TaxKernel.K.«vatRegistered».name).all (· == .bool true) then throw "domestic VAT account not established"
    let totalFact := (facts "invoiceTotalExVat").head?
    let total := totalFact.bind (·.getNat?.toOption)
    let completeFact := (facts "invoiceComplete").head?
    let complete := completeFact.bind (·.getBool?.toOption)
    if totalFact.isSome != total.isSome || completeFact.isSome != complete.isSome ||
        total.any (fun amount => amount < amounts.sum || (complete == some true && amount != amounts.sum)) then
      throw "pre-tax invoice total conflicts with the purchase lines"
    let some amount := total.orElse (fun _ => if complete == some true then some amounts.sum else none) |
      throw "pre-tax total of the invoice not established by a receipt or a complete set of lines"
    if amount < 500000 then continue
    if payment != some "paidInCash" then throw "full settlement in cash or by a noncash method not established"
    let issue := (facts "invoiceIssueDate").head?
    let paid := (facts "paymentDate").head?
    for value in (issue.toList ++ paid.toList) do
      unless value.getStr?.toOption.any (fun text => validDate text && dateYear? text == some year) do throw "invoice date or payment year not established"
    if let some value := issue then
      let month := ((value.getStr?.toOption.getD "").take 7).toString
      if (field company TaxKernel.K.«vatPeriod».name).any (fun val => val.getStr?.toOption.any (· < month)) ||
          group.any (fun (row, _) => (field row TaxKernel.K.«date».name).any (fun val => val.getStr?.toOption.any (fun text => (text.take 7).toString < month))) then
        throw "invoice issued after the recorded purchase or return period"
    if let some value := paid then
      let date := value.getStr?.toOption.getD ""
      let month := (date.take 7).toString
      if issue.any (fun val => val.getStr?.toOption.any (· > date)) ||
          !(field company TaxKernel.K.«vatPeriod».name).all (· == .str month) ||
          group.any (fun (row, _) => field company TaxKernel.K.«vatPeriod».name == none && (field row TaxKernel.K.«date».name).all (fun val => val.getStr?.toOption.all (fun text => (text.take 7).toString != month))) then
        throw "payment timing requires a separate return-period determination"
    denied := group.map Prod.snd ++ denied
  return denied

private def supplierExclusions (g : CanonGlobal) : Except String (List Nat) := do
  if g.entity != .company then return []
  let rows := TaxKernel.K.«inputs».arr (R4.companyJson g)
  let fallback := ((lineDate? g).bind dateYear?).getD g.year
  let active := rows.toList.zipIdx.filter fun (row, _) => TaxKernel.K.«net».int row != 0
  let mut denied := []
  for (row, index) in active do
    let field := fun key => (row.getObjVal? key).toOption
    let regime := (TaxKernel.K.«supplierRegime».str row).toUpper
    let kind := TaxKernel.K.«supplierKind».str row
    if (field "supplierRegime").isNone && !(kind == "individual" && (field "supplierTurnover").isSome) then continue
    if (field "supplierRegime").isSome && !["IGL", "RRN", "RSI"].contains regime then throw "unclassified supplier regime"
    let amount := (field "supplierTurnover").bind (·.getNat?.toOption)
    let registered := (field "supplierVatRegistered").bind (·.getBool?.toOption)
    if amount.isSome != (field "supplierTurnover").isSome || registered.isSome != (field "supplierVatRegistered").isSome then throw "invalid supplier turnover or registration"
    if regime == "RRN" || regime == "RSI" then
      if registered == some false then throw "conflicting supplier registration and invoicing regime"
      continue
    if regime.isEmpty && (registered == some true || amount.any (· >= 50000000)) then
      if registered == some false then throw "a supplier outside the IGL limit is not established as VAT registered"
      continue
    let some year := EventYear.ofRow fallback row | throw "purchase year is not established"
    let some net := (field "net").bind (·.getNat?.toOption) | throw "credit note or invalid consideration"
    if (field "supplierKind").any (· != .str "individual") || registered == some true ||
        (field "supplierTurnoverYear").any (fun val => amount.isNone || val.getNat?.toOption != some year) ||
        amount.any (fun total => total < net || total >= 50000000) || net >= 50000000 || (year == 2026 && amount.isNone) then
      throw "supplier status, annual HT receipts or the threshold-crossing transaction is unresolved"
    if !(field "buyerVatRegistered").all (· == .bool true) || !(field "transactionKind").all (· == .str "domesticSale") ||
        !["imported", "export", "reverseCharge", "invoiceCorrected", "tdSupplierRealRegime"].all (fun key => (field key).all (· == .bool false)) ||
        (field "customsProcedure").isSome || !["supplierCountry", "supplyCountry", "saleCountry", "serviceCountry", "destinationCountry"].all
          (fun key => (field key).all (fun val => val.getStr?.toOption.any (fun place => place.toUpper == "TD"))) then
      throw "domestic direct purchase not established; cross-border, self-assessment or corrections require separate treatment"
    let billed := (field "invoiceVatAmount").bind (·.getNat?.toOption)
    let shown := (field "invoiceVatShown").bind (·.getBool?.toOption)
    if billed.isSome != (field "invoiceVatAmount").isSome || shown.isSome != (field "invoiceVatShown").isSome ||
        (shown == some false && billed.any (· > 0)) then throw "inconsistent VAT invoice particulars"
    denied := index :: denied
  if denied.isEmpty then return []
  if rows.size != g.company.inputs.length then throw "cannot match invoices to purchase inputs"
  let ref := fun (row : Json) => (TaxKernel.K.«invoiceRef».str row).trimAscii.toString
  if active.length > 1 && active.any (fun (row, _) => (ref row).isEmpty) then throw "separate supplier invoices not identified"
  if active.any (fun (row, index) => denied.contains index && active.any (fun (peer, other) => ref row == ref peer && !denied.contains other)) then
    throw "inconsistent or incomplete supplier classification within one invoice"
  for (row, index) in active do
    if !denied.contains index then continue
    let issuer := TaxKernel.K.«supplierId».str row
    let group := active.filter fun (peer, other) => denied.contains other && (ref peer == ref row || (!issuer.isEmpty && TaxKernel.K.«supplierId».str peer == issuer))
    let net := group.foldl (fun total item => total + TaxKernel.K.«net».int item.1) 0
    let totals := group.filterMap fun item => (item.1.getObjVal? TaxKernel.K.«supplierTurnover».name).toOption.bind (·.getNat?.toOption)
    if net >= 50000000 || totals.any (fun total => Int.ofNat total < net || totals.any (· != total)) ||
        group.any (fun (peer, _) => ref peer == ref row && !issuer.isEmpty && (peer.getObjVal? TaxKernel.K.«supplierId».name).toOption.any (· != .str issuer)) then
      throw "purchase totals or supplier identity conflict with the declared annual regime"
  return denied

private def fuelExclusions (g : CanonGlobal) : Except String (List Nat) := do
  if g.entity != .company || missingAttestation g then return []
  let company := R4.companyJson g
  let rows := TaxKernel.K.«inputs».arr company
  let fuel := fun (row : Json) => ["diesel", "petrol"].contains (TaxKernel.K.«good».str row)
  let active := rows.toList.zipIdx.filter fun (row, _) => fuel row && TaxKernel.K.«net».int row != 0
  if active.isEmpty then return []
  let prior := ((InvoiceMentions.exclusions g).toOption.getD []) ++ ((supplierExclusions g).toOption.getD []) ++ ((cashExclusions g).toOption.getD [])
  let year := ((lineDate? g).bind dateYear?).getD g.year
  let field := fun (row : Json) key => (row.getObjVal? key).toOption
  let sales := TaxKernel.K.«sales».arr company
  let mut denied := []
  for (row, index) in active do
    if prior.contains index then continue
    let value := field row
    let same := fun key expected => (value key).all (· == expected)
    if rows.size != g.company.inputs.length || EventYear.ofRow year row != some year || !same "year" (toJson year) || TaxKernel.K.«net».int row < 0 ||
        !["imported", "buyerImported", "reverseCharge", "export", "invoiceCorrected", "financeLease", "fixedAsset"].all (fun key => same key (.bool false)) ||
        (strList g.raw "importedGoods").contains (TaxKernel.K.«good».str row) ||
        ["customsProcedure", "hs", "expenseKind", "serviceKind"].any (fun key => (value key).isSome) ||
        !["currency", "invoiceCurrency"].all (fun key => same key (.str "XAF")) || ![g.raw, company].all (fun rec => (field rec TaxKernel.K.«currency».name).all (· == .str "XAF")) ||
        !["supplyCountry", "saleCountry", "supplierCountry", "destinationCountry"].all (fun key => (value key).all (fun country => country.getStr?.toOption.any (·.toUpper == "TD"))) ||
        !(value "sub").all (fun detail => if TaxKernel.K.«good».str row == "diesel" then detail == .str "motorDiesel" else detail == .str "motorPetrol" || detail == .str "superPetrol") then
      throw "domestic motor fuel, document, currency, date or correction not established"
    let tx := TaxKernel.K.«transactionKind».str row
    if !["domesticSale", "wholesaleDistribution", "retailResale"].contains tx && (value "transactionKind").isSome then throw "supply stage not established as domestic"
    if !same "buyerVatRegistered" (.bool true) || !(field company TaxKernel.K.«vatRegistered».name).all (· == .bool true) ||
        sales.any (fun sale => TaxKernel.K.«net».int sale != 0 && fuel sale) then throw "fuel output or purchaser registration needs separate assessment"
    let resale := (value "forResale").bind (·.getBool?.toOption)
    let stated := (value "purchasePurpose").bind (·.getStr?.toOption)
    let purpose := resale.orElse (fun _ => stated.map (· == "resale"))
    let role := TaxKernel.K.«buyerRole».str row
    if resale.isSome != (value "forResale").isSome || !(value "purchasePurpose").all (fun item => item == .str "ownUse" || item == .str "resale") ||
        resale.any (fun flag => stated.any (fun text => flag != (text == "resale"))) || !(value "buyerRole").all (fun item => item.getStr?.toOption.any (["wholesaler", "importer", "retailerOnly", "endUser"].contains ·)) ||
        (purpose == some true && role == "endUser") then throw "inconsistent purchaser capacity or purchase purpose"
    if purpose == some false || role == "endUser" || role == "retailerOnly" then
      denied := index :: denied
      continue
    if purpose != some true || !["wholesaler", "importer"].contains role then throw "own use or purchase for resale by an importer or wholesaler not established"
    let net := TaxKernel.K.«net».int row
    let expected := (TdGlobal.vatX.standard * net) / BP
    let receipt := TaxKernel.K.«invoiceRef».str row
    if !(tx == "wholesaleDistribution" || (tx == "domesticSale" && value "saleChannel" == some (.str "wholesale"))) ||
        !same "supplierRole" (.str "wholesaler") || !(value "saleChannel").all (· == .str "wholesale") ||
        ["distributorApproved", "fuelLiftedFrom"].any (fun key => (value key).isSome) || !same "vatExempt" (.bool false) ||
        !(value "supplierVatRegistered" == some (.bool true) || ["RRN", "RSI"].contains (TaxKernel.K.«supplierRegime».str row).toUpper) ||
        !same "supplierVatRegistered" (.bool true) || field company TaxKernel.K.«vatRegistered».name != some (.bool true) ||
        field company TaxKernel.K.«vatActivity».name != some (.str "taxableOnly") || sales.any (fun sale => TaxKernel.K.«net».int sale != 0 && (TaxKernel.K.«good».str sale != "other" || (field sale TaxKernel.K.«vatExempt».name).any (· != .bool false) || (field sale TaxKernel.K.«sub».name).isSome || (field sale TaxKernel.K.«hs».name).isSome)) ||
        value "invoiceFormat" != some (.str "normalizedElectronic") || receipt.trimAscii.isEmpty || (TaxKernel.K.«invoiceNumber».str row).trimAscii.isEmpty ||
        rows.toList.countP (fun peer => TaxKernel.K.«net».int peer != 0 && (TaxKernel.K.«invoiceRef».str peer == receipt || TaxKernel.K.«invoiceNumber».str peer == TaxKernel.K.«invoiceNumber».str row)) != 1 ||
        value "invoiceTotalExVat" != some (toJson net) || !same "invoiceVatShown" (.bool true) || expected ≤ 0 || value "invoiceVatAmount" != some (toJson expected) ||
        (value "date").isNone || value "invoiceIssueDate" != value "date" || (field company TaxKernel.K.«vatPeriod».name).isNone ||
        (net ≥ 500000 && !(value "invoicePayment").any (fun mode => mode == .str "paidByBank" || mode == .str "unpaid")) then
      throw "taxable wholesale distribution, taxable activity, normalized invoice tax or period not established for the resale exception"
  return denied

def view (g : CanonGlobal) : CanonGlobal :=
  if !missingAttestation g then InvoiceMentions.remove g (((InvoiceMentions.exclusions g).toOption.getD []) ++ ((PurchaseExpense.excluded g).toOption.getD []) ++ ((supplierExclusions g).toOption.getD []) ++ ((cashExclusions g).toOption.getD []) ++ ((fuelExclusions g).toOption.getD [])) else
    { g with company := { g.company with inputs := [] }, raw := g.raw.setObjVal! TaxKernel.K.«company».name ((R4.companyJson g).setObjVal! TaxKernel.K.«inputs».name (.arr #[])) }

private def month? (text : String) : Option String := do
  guard (validDate text && (dateYear? text).any (fun year => year == 2025 || year == 2026))
  return (text.take 7).toString

private def period (g : CanonGlobal) : Except String (Option String) := do
  let company := R4.companyJson g
  let keyYear := ((lineDate? g).bind dateYear?).getD g.year
  let mut common : Option String := none
  let explicit := (company.getObjVal? TaxKernel.K.«vatPeriod».name).isOk
  if explicit then
    let some month := month? (TaxKernel.K.«vatPeriod».str company ++ "-01") | throw "invalid VAT return month"
    if dateYear? (month ++ "-01") != some keyYear then throw "return month outside the assessment year"
    common := some month
  let mut undated := false
  for item in TaxKernel.K.«sales».arr company ++ TaxKernel.K.«inputs».arr company do
    if TaxKernel.K.«net».int item == 0 then continue
    if !(item.getObjVal? TaxKernel.K.«date».name).isOk then undated := true else
      let some month := month? (TaxKernel.K.«date».str item) | throw "invalid transaction date for the VAT return"
      if dateYear? (month ++ "-01") != some keyYear then throw "transaction month outside the assessment year"
      if common.any (· != month) then throw "transactions do not belong to a single VAT return month"
      common := some month
  if undated && !explicit then return none
  return common

private def settle (g : CanonGlobal) (entry : Charge) : Option Charge × Option String := Id.run do
  if g.entity != .company || entry.event != "supplies" || entry.oecd != .vat then return (some entry, none)
  let co := R4.companyJson g
  let fuel := fuelExclusions g
  if fuel.toOption.isNone then return (none, none)
  let entry := if fuel.toOption.any (!·.isEmpty) then { entry with statute := entry.statute ++ "; CGI art. 241, 4° : TVA sur les produits pétroliers exclue, sauf carburants achetés pour la revente par des importateurs ou grossistes." } else entry
  let cash := if missingAttestation g then .ok [] else cashExclusions g
  if let .error why := cash then return (none, some ("CGI art. 241, 6°: " ++ why ++ "; net business VAT not determined."))
  let entry := if cash.toOption.any (!·.isEmpty) then { entry with statute := entry.statute ++ "; CGI art. 241, 6° : TVA sur facture payée en espèces d’un montant hors taxes égal ou supérieur à 500 000 FCFA exclue du droit à déduction." } else entry
  let supplier := supplierExclusions g
  if supplier.toOption.isNone then return (none, none)
  let entry := if !missingAttestation g && supplier.toOption.any (!·.isEmpty) then
    { entry with statute := entry.statute ++ "; CGI art. 247 I–III : la facture du fournisseur IGL ne transmet aucun droit à déduction, même si la TVA y figure." } else entry
  let reject := fun (why : String) => (none, some ("CGI arts. 147-V / 891: " ++ why ++ "; business VAT settlement not determined."))
  let mentions := if missingAttestation g then .ok [] else InvoiceMentions.exclusions g
  if let .error why := mentions then return (none, some ("CGI art. 246 I: " ++ why ++ "; net business VAT not computed."))
  let entry := if mentions.toOption.any (!·.isEmpty) then { entry with statute := entry.statute ++ "; CGI art. 246 I : aucune déduction de TVA sur les factures dont une mention obligatoire autre que le NIF est expressément absente." } else entry
  if !missingAttestation g && (PurchaseExpense.excluded g).toOption.isNone then return (none, none)
  let entry := if !missingAttestation g && (PurchaseExpense.excluded g).toOption.any (!·.isEmpty) then
    { entry with statute := entry.statute ++ "; CGI arts. 240 et 241, 1° : TVA sur les dépenses de services désignées exclue du droit à déduction." } else entry
  if hasInputs g && (co.getObjVal? TaxKernel.K.«nifAttested».name).toOption.any (fun value => !value.getBool?.isOk) then return reject "invalid NIF attestation status"
  let border := (TaxKernel.K.«inputs».arr co).any (fun row => (row.getObjVal? TaxKernel.K.«reverseCharge».name).toOption.any (· != .bool false) || (row.getObjVal? TaxKernel.K.«imported».name).toOption.any (· != .bool false) || (row.getObjVal? TaxKernel.K.«customsProcedure».name).isOk || (row.getObjVal? TaxKernel.K.«supplierCountry».name).toOption.any (fun value => (value.getStr?.toOption.getD "").toUpper != "TD"))
  if (missingAttestation g || entry.due < 0) && border then return reject "purchase-side VAT or cross-border deduction timing must be assessed separately"
  if missingAttestation g then
    if (co.getObjVal? TaxKernel.K.«taxpayerKind».name).toOption.any (fun value => !["company", "legalPerson"].contains (value.getStr?.toOption.getD "")) then return reject "taxpayer outside the verified legal-person case"
    if g.company.inputs.any (·.net < 0) then return reject "purchase corrections must be assessed separately from deduction entitlement"
  if !hasInputs g && !(co.getObjVal? TaxKernel.K.«vatPeriod».name).isOk && entry.due >= 0 then return (some entry, none)
  let result := period (if missingAttestation g then view g else g)
  if let .error why := result then return reject why
  if entry.due >= 0 then
    if missingAttestation g then return (some { entry with statute := entry.statute ++ "; CGI art. 147 V : faute d’attestation du NIF, aucune TVA d’amont déduite." }, none)
    return (some entry, none)
  if g.company.inputs.any (·.net < 0) || g.company.sales.any (·.net < 0) then return reject "credit notes or corrections are not an ordinary deductible-input surplus"
  let some month := result.toOption.join | return reject "a negative aggregate is not a cash refund; no single return month established"
  return (some { entry with gross := 0, credit := 0, due := 0, statute := entry.statute ++ "; CGI art. 891 I–III : excédent mensuel, aucun remboursement automatique." },
    some s!"CGI art. 891: calculated {month} input VAT surplus {(-entry.due)} XAF, not a cash payment. Subsequent offset, validation and any refund decision are not assessed.")

def family (original : Family) : Family :=
  { original with run := fun args g previous =>
      let assessed := (original.run args (view g) previous).filterMap fun entry => (settle g entry).1
      if g.consumption.isEmpty || missingAttestation g || (!(InvoiceMentions.exclusions g).toOption.any (!·.isEmpty) && !(PurchaseExpense.excluded g).toOption.any (!·.isEmpty) && !(supplierExclusions g).toOption.any (!·.isEmpty) && !(cashExclusions g).toOption.any (!·.isEmpty) && !(fuelExclusions g).toOption.any (!·.isEmpty)) then assessed else
        let supplies := fun (entry : Charge) => entry.oecd == .vat && entry.event == "supplies"
        (original.run args g previous).filter (fun entry => !supplies entry) ++ assessed.filter supplies }

def notes (original : Family) (args : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company || (g.company.inputs.isEmpty && !((R4.companyJson g).getObjVal? TaxKernel.K.«vatPeriod».name).isOk && !g.company.sales.any (·.net < 0)) then []
  else if let .error why := supplierExclusions g then ["CGI arts. 229/247: " ++ why ++ "; net business VAT not computed."]
  else if let .error why := fuelExclusions g then ["CGI arts. 227/230/239/241, 4°: " ++ why ++ "; net business VAT not computed."]
  else if let .error why := PurchaseExpense.excluded g then
    if !missingAttestation g then ["CGI art. 241: " ++ why ++ "; net business VAT not computed."] else (original.run args (view g) []).filterMap fun entry => (settle g entry).2
  else if hasInputs g && g.company.sales.isEmpty then ["CGI art. 891: input-only return; the right to a credit and any settlement are not determined. No refund inferred."]
  else (original.run args (view g) []).filterMap fun entry => (settle g entry).2

end TdGlobal.VatSettlement
