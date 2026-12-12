import TdGlobal.EventYear
import R4Common
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.PurchaseExpense
open Lean TaxKernel TaxKernel.Global

private def categories := ["housing", "accommodation", "catering", "reception", "entertainmentShow", "vehicleRental", "passengerTransport"]

def excluded (g : CanonGlobal) : Except String (List Nat) := do
  if g.entity != .company then return []
  let rows := TaxKernel.K.«inputs».arr (R4.companyJson g)
  let year := ((lineDate? g).bind dateYear?).getD g.year
  let mut excluded := []
  for (row, index) in rows.toList.zipIdx do
    if TaxKernel.K.«net».int row == 0 then continue
    let good := TaxKernel.K.«good».str row
    let kind := TaxKernel.K.«expenseKind».str row
    let passenger := good == "transport" && TaxKernel.K.«transportSubject».str row == "passengers"
    if !(["hotels", "restaurants"].contains good || passenger || categories.contains kind) then continue
    let field := fun key => (row.getObjVal? key).toOption
    if rows.size != g.company.inputs.length || (EventYear.ofRow year row) != some year ||
        !(field "year").all (fun value => value.getNat?.toOption == some year) || TaxKernel.K.«net».int row < 0 then
      throw "purchase identity, date or correction requires separate assessment"
    if !["imported", "reverseCharge", "export", "invoiceCorrected", "financeLease", "forResale", "fixedAsset"].all (fun key => (field key).all (· == .bool false)) ||
        (field "customsProcedure").isSome ||
        (!((field "imported") == some (.bool false)) && (strList g.raw "importedGoods").contains good) ||
        !["supplierCountry", "supplyCountry", "saleCountry", "serviceCountry", "destinationCountry", "propertyCountry"].all (fun key => (field key).all (fun value => value.getStr?.toOption.any (fun country => country.toUpper == "TD"))) then
      throw "non-domestic, resale, capital, lease-finance or correction facts require separate assessment"
    if !(field "routeCountries").all (fun value => value.getArr?.toOption.any (fun route => route.size ≥ 2 && route.all (fun place => place.getStr?.toOption.any (fun country => country.toUpper == "TD")))) then
      throw "passenger itinerary is not established as domestic"
    let coherent := match good with
      | "hotels" => (field "expenseKind").isNone || kind == "accommodation"
      | "restaurants" => (field "expenseKind").isNone || kind == "catering" || kind == "reception"
      | "transport" => ((field "expenseKind").isNone || kind == "passengerTransport") && (field "transportSubject").all (· == .str "passengers")
      | "rent" => kind == "housing"
      | "other" => categories.contains kind
      | _ => false
    let passengerExpense := passenger || kind == "passengerTransport"
    let carriage := (field "transportSubject").all (· == .str "passengers") && (field "transportService").all (· == .str "carriage")
    let housing := good == "hotels" || ["housing", "accommodation"].contains kind
    let premises := (field "leaseKind").all (fun value => value.getStr?.toOption.any (fun lease => ["barePremises", "bareResidentialBuilding"].contains lease))
    if !coherent || (passengerExpense && !carriage) || (housing && !premises) then
      throw "reported purchase category and expense purpose conflict"
    excluded := index :: excluded
  return excluded

end TdGlobal.PurchaseExpense
