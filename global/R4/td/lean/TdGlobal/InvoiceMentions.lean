import TdGlobal.EventYear
import R4Common
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.InvoiceMentions
open Lean TaxKernel TaxKernel.Global

private def required := ["number", "issueDate", "quantity", "description", "unitPriceExVat", "vatRate", "vatAmount", "totalExVat", "totalIncVat"]

def exclusions (g : CanonGlobal) : Except String (List Nat) := do
  if g.entity != .company then return []
  let company := R4.companyJson g
  let rows := TaxKernel.K.«inputs».arr company
  let items := rows.toList.zipIdx.filter (fun (row, _) => TaxKernel.K.«net».int row != 0)
  if !items.any (fun (row, _) => (row.getObjVal? TaxKernel.K.«invoiceMissingFields».name).isOk) then return []
  let mut defects : List Nat := []
  for (row, index) in items do
    if let .ok value := row.getObjVal? TaxKernel.K.«invoiceMissingFields».name then
      let some fields := value.getArr?.toOption | throw "invalid list of missing invoice particulars"
      if fields.isEmpty then continue
      if !fields.all (fun field => field.getStr?.toOption.any required.contains) then
        throw "unclassified missing invoice particular; NIF and electronic-form conditions require separate assessment"
      defects := index :: defects
  if defects.isEmpty then return []
  if rows.size != g.company.inputs.length then throw "cannot match purchase lines to documents"
  let ref := fun (row : Json) => (TaxKernel.K.«invoiceRef».str row).trimAscii.toString
  if items.any (fun (row, _) => (row.getObjVal? TaxKernel.K.«invoiceRef».name).isOk && (ref row).isEmpty) then throw "invalid invoice identity"
  if items.length > 1 && items.any (fun (row, _) => (ref row).isEmpty) then throw "separate invoices or common invoice identity not established"
  let refs := items.filterMap (fun (row, index) => if defects.contains index then some (ref row) else none)
  let mut denied : List Nat := []
  let year := ((lineDate? g).bind dateYear?).getD g.year
  for (row, index) in items do
    if !refs.contains (ref row) then continue
    let val := fun key => (row.getObjVal? key).toOption
    let missing := fun (key : String) => items.any (fun (source, _) => ref source == ref row && (strList source "invoiceMissingFields").contains key)
    if (missing "number" && !(TaxKernel.K.«invoiceNumber».str row).isEmpty) || (missing "issueDate" && !(TaxKernel.K.«invoiceIssueDate».str row).isEmpty) then
      throw "reported invoice particulars conflict within a document"
    if TaxKernel.K.«net».int row < 0 || (EventYear.ofRow year row).isNone ||
        !["imported", "export", "reverseCharge", "invoiceCorrected"].all (fun key => (val key).all (· == .bool false)) ||
        (val "customsProcedure").isSome ||
        !["supplierCountry", "supplyCountry", "saleCountry", "destinationCountry"].all (fun key => (val key).isNone || (strField row key).toUpper == "TD") then
      throw "customs, foreign supply, corrections or transaction date require separate assessment"
    denied := index :: denied
  return denied

def remove (g : CanonGlobal) (indices : List Nat) : CanonGlobal := Id.run do
  if indices.isEmpty then return g
  let company := R4.companyJson g
  let keep := fun (index : Nat) => !indices.contains index
  let inputs := g.company.inputs.zipIdx.filterMap (fun (item, index) => if keep index then some item else none)
  let raw := (TaxKernel.K.«inputs».arr company).toList.zipIdx.filterMap (fun (row, index) => if keep index then some row else none)
  return { g with company := { g.company with inputs }, raw := g.raw.setObjVal! TaxKernel.K.«company».name (company.setObjVal! TaxKernel.K.«inputs».name (.arr raw.toArray)) }

end TdGlobal.InvoiceMentions
