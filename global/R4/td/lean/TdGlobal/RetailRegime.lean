import TdGlobal.EventYear
import TdGlobal.OutboundDividend
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.RetailRegime
open Lean TaxKernel TaxKernel.Global

-- provenance: statute (LF 2026 art. 30, CGI art. 229 (nouveau) I, II, IV: réel from 500 millions, RSI 100-500 millions, IGL below 50 millions of FCFA hors taxe)
def iglMax : Nat := 50000000
def rsiMin : Nat := 100000000
def rrnMin : Nat := 500000000

private inductive Invoice where
  | ordinary (row : Json)
  | igl
  | motorRetail
  | motorUnknown
  | ceramicExempt
  | ceramicUnknown
  | foreignSupply
  | territoryUnknown
  | unknown

private def motorFuel (row : Json) := ["petrol", "diesel"].contains (TaxKernel.K.«good».str row)

private def motorInvoice (year : Nat) (row : Json) (importDefault : Bool) : Invoice := Id.run do
  let val := fun key => (row.getObjVal? key).toOption
  let same := fun key expected => (val key).all (· == expected)
  let kind := TaxKernel.K.«transactionKind».str row
  let role := TaxKernel.K.«supplierRole».str row
  let channel := TaxKernel.K.«saleChannel».str row
  let receipt := (val "invoiceVatAmount").bind (·.getNat?.toOption)
  let shown := (val "invoiceVatShown").bind (·.getBool?.toOption)
  if EventYear.ofRow year row != some year || !(same "year" (toJson year)) || !(val "amount").any (·.getNat?.isOk) ||
      !["currency", "invoiceCurrency"].all (fun key => same key (.str "XAF")) ||
      !["buyerVatRegistered", "buyerImported", "reverseCharge", "export", "invoiceCorrected", "forResale"].all (fun key => same key (.bool false)) ||
      ["customsProcedure", "hs", "serviceKind"].any (fun key => (val key).isSome) ||
      !["supplierCountry", "saleCountry", "supplyCountry", "destinationCountry"].all (fun key => (val key).isNone || (strField row key).toUpper == "TD") then return .motorUnknown
  if !(val "imported").all (·.getBool?.isOk) || ((importDefault || TaxKernel.K.«imported».bool row false) && !["domesticSale", "retailResale"].contains kind) ||
      !(val "transactionKind").all (fun value => value == .str "domesticSale" || value == .str "retailResale") ||
      !(val "saleChannel").all (fun value => value == .str "pump" || value == .str "retail") then return .motorUnknown
  let diesel := TaxKernel.K.«good».str row == "diesel"
  if !(val "sub").all (fun value => if diesel then value == .str "motorDiesel" else value == .str "motorPetrol" || value == .str "superPetrol") ||
      receipt.isSome != (val "invoiceVatAmount").isSome || shown.isSome != (val "invoiceVatShown").isSome ||
      receipt.any (· > 0) || (shown == some true && receipt != some 0) then return .motorUnknown
  if (kind == "retailResale" || role == "retailer") && ((val "supplierRole").isNone || role == "retailer" || role == "approvedDistributor") then return .motorRetail
  if channel == "pump" && (diesel || TaxKernel.K.«sub».str row == "superPetrol") &&
      val "distributorApproved" == some (.bool true) && TaxKernel.K.«fuelLiftedFrom».str row == "societeDeRaffinageDeNDjamena" &&
      ((val "supplierRole").isNone || role == "approvedDistributor") then return .motorRetail
  return .motorUnknown

private def addressed (row : Json) :=
  ["supplierRegime", "supplierTurnover", "supplierTurnoverYear", "supplierKind", "supplierVatRegistered"].any (fun key => (row.getObjVal? key).isOk)

private def classify (fallback : Nat) (row : Json) (importDefault : Bool) : Invoice := Id.run do
  if motorFuel row then return motorInvoice fallback row importDefault
  if !addressed row then return .ordinary row
  let val := fun key => (row.getObjVal? key).toOption
  let same := fun key expected => (val key).all (· == expected)
  let some year := EventYear.ofRow fallback row | return .unknown
  if TaxKernel.K.«amount».int row < 0 || !(same "buyerVatRegistered" (.bool false)) || !(same "reverseCharge" (.bool false)) ||
      !(same "export" (.bool false)) || (val "customsProcedure").isSome || !(same "transactionKind" (.str "domesticSale")) ||
      !["supplierCountry", "saleCountry", "supplyCountry", "destinationCountry"].all (fun key => (val key).isNone || (strField row key).toUpper == "TD") then return .unknown
  if !(val "imported").all (·.getBool?.isOk) || (TaxKernel.K.«imported».bool row importDefault && TaxKernel.K.«transactionKind».str row != "domesticSale") then return .unknown
  let turnover := (val "supplierTurnover").bind (·.getNat?.toOption)
  let registered := (val "supplierVatRegistered").bind (·.getBool?.toOption)
  let vat := (val "invoiceVatAmount").bind (·.getNat?.toOption)
  if turnover.isSome != (val "supplierTurnover").isSome || registered.isSome != (val "supplierVatRegistered").isSome || vat.isSome != (val "invoiceVatAmount").isSome then return .unknown
  if (val "supplierTurnoverYear").any (fun value => turnover.isNone || value.getNat?.toOption != some year) then return .unknown
  let kind := TaxKernel.K.«supplierKind».str row
  let regime := (TaxKernel.K.«supplierRegime».str row).toUpper
  if (val "supplierKind").isSome && !["individual", "legalPerson", "company"].contains kind then return .unknown
  if (val "supplierRegime").isSome && !["IGL", "RSI", "RRN"].contains regime then return .unknown
  let shown := (val "invoiceVatShown").bind (·.getBool?.toOption)
  if shown.isSome != (val "invoiceVatShown").isSome || (shown == some false && vat.any (· > 0)) then return .unknown
  if regime == "IGL" || (regime.isEmpty && kind == "individual" && turnover.any (· < iglMax) && registered != some true) then
    if ["legalPerson", "company"].contains kind || registered == some true || turnover.any (· ≥ iglMax) || shown == some true || vat.any (· > 0) ||
        !(same "tdSupplierRealRegime" (.bool false)) || turnover.any (fun amount => Int.ofNat amount < TaxKernel.K.«amount».int row) then return .unknown
    return .igl
  if registered == some false || shown == some false || vat == some 0 || (regime == "RSI" && turnover.any (· ≥ rrnMin)) then return .unknown
  let real := regime == "RRN" || turnover.any (· ≥ rrnMin)
  let simplified := regime == "RSI" || (regime.isEmpty && registered != some true && turnover.any (fun amount => amount ≥ rsiMin && amount < rrnMin))
  if !real && !simplified && registered != some true then return .unknown
  if TaxKernel.K.«good».str row == "restaurants" && year == 2025 && (real || simplified) then
    if !(same "tdSupplierRealRegime" (.bool real)) then return .unknown
    return .ordinary (row.setObjVal! TaxKernel.K.«tdSupplierRealRegime».name (.bool real))
  return .ordinary row

private def ceramicCode (row : Json) : String :=
  let code := (row.getObjVal? TaxKernel.K.«hs».name).toOption
  (code.bind (·.getStr?.toOption)).getD ((code.bind (·.getNat?.toOption)).map toString |>.getD "")

private def brickLine (row : Json) : Bool :=
  let code := ceramicCode row
  ["firedBuildingBrick", "firedClayPaver"].contains (TaxKernel.K.«sub».str row) || code.startsWith "690410" || code.startsWith "6904.10"

private def brickInvoice (year : Nat) (row : Json) (importDefault : Bool) : Invoice := Id.run do
  let val := fun key => (row.getObjVal? key).toOption
  let same := fun key expected => (val key).all (· == expected)
  let sub := TaxKernel.K.«sub».str row
  let paver := sub == "firedClayPaver"
  let countries := ["origin", "originCountry", "countryOfOrigin", "manufactureCountry", "countryOfManufacture"]
  if TaxKernel.K.«good».str row != "other" || EventYear.ofRow year row != some year || !(same "year" (toJson year)) ||
      !(val "amount").any (·.getNat?.isOk) || !(same "isPaver" (.bool paver)) || !(same "transactionKind" (.str "domesticSale")) ||
      !["invoiceCurrency", "currency"].all (fun key => same key (.str "XAF")) || importDefault ||
      !["imported", "export", "buyerImported", "buyerVatRegistered", "reverseCharge", "invoiceCorrected", "forResale"].all (fun key => same key (.bool false)) ||
      ["customsProcedure", "serviceKind"].any (fun key => (val key).isSome) || !countries.any (fun key => (val key).isSome) ||
      !(countries ++ ["supplyCountry", "destinationCountry", "supplierCountry", "saleCountry"]).all (fun key => (val key).isNone || (strField row key).toUpper == "TD") then return .ceramicUnknown
  if paver then
    if (val "hs").isSome then return .ceramicUnknown
  else if !(same "sub" (.str "firedBuildingBrick")) || ((val "hs").isSome && !["6904.10", "690410"].contains (ceramicCode row)) then return .ceramicUnknown
  let seller := (TaxKernel.K.«supplierRegime».str row).toUpper
  let maker := (TaxKernel.K.«producerRegime».str row).toUpper
  let direct := TaxKernel.K.«supplierRole».str row == "manufacturer"
  if paver then
    if (val "producerRegime").isSome && !["IGL", "RSI", "RRN"].contains maker then return .ceramicUnknown
    if direct && (val "supplierRegime").isSome && !["IGL", "RSI", "RRN"].contains seller then return .ceramicUnknown
    if direct && !maker.isEmpty && !seller.isEmpty && maker != seller then return .ceramicUnknown
    let turnover := (val "supplierTurnover").bind (·.getNat?.toOption)
    let regime := if !maker.isEmpty || !direct then maker else if !seller.isEmpty then seller else if turnover.any (· ≥ rrnMin) then "RRN" else ""
    if direct then
      if turnover.isSome != (val "supplierTurnover").isSome || !(same "supplierTurnoverYear" (toJson year)) ||
          (turnover.any (· ≥ rrnMin) && regime != "RRN") || (regime == "IGL" && (turnover.any (· ≥ iglMax) ||
          !(same "supplierVatRegistered" (.bool false)) || !(same "supplierKind" (.str "individual")))) then return .ceramicUnknown
      if regime == "RRN" && !(same "supplierVatRegistered" (.bool true)) then return .ceramicUnknown
    if regime == "RRN" then
      if !(same "vatExempt" (.bool false)) then return .ceramicUnknown
      if (val "invoiceVatAmount").isSome || (val "invoiceVatShown").isSome then
        -- L063 (reviewer D2): `amount` is a whole number ≥ 0 here (the guard above returns `.ceramicUnknown` when
        -- `amount` is not a natural number, `getNat?`), so `.nat` does not clamp a credit note: none reaches this line.
        if seller != "IGL" && (!(same "invoiceVatShown" (.bool true)) || !(same "invoiceVatAmount" (toJson (TaxKernel.K.«amount».nat row * 77 / 477)))) then return .ceramicUnknown
      return classify year (if direct then row.setObjVal! TaxKernel.K.«supplierRegime».name (.str "RRN") else row) false
    if !["IGL", "RSI"].contains regime then return .ceramicUnknown
  if !(same "vatExempt" (.bool true)) || !(same "invoiceVatAmount" (toJson (0 : Nat))) ||
      ((val "invoiceVatShown").any (fun shown => shown != .bool false && (shown != .bool true || (val "invoiceVatAmount") != some (toJson (0 : Nat))))) then return .ceramicUnknown
  return .ceramicExempt

private def located (row : Json) : Bool :=
  ["clothing", "other"].contains (TaxKernel.K.«good».str row) &&
    ["deliveryCountry", "serviceUseCountry", "serviceExploitationCountry", "serviceUseCountries"].any (fun key => (row.getObjVal? key).isOk)

private def territory (year : Nat) (row : Json) (importDefault : Bool) : Option Invoice := Id.run do
  if !located row then return none
  let val := fun key => (row.getObjVal? key).toOption
  let same := fun key expected => (val key).all (· == expected)
  let country := fun key => (strField row key).toUpper
  let good := TaxKernel.K.«good».str row
  let kind := TaxKernel.K.«supplyKind».str row
  let digital := good == "other" && kind == "automatedDigitalService"
  let tangible := (good == "clothing" && (val "supplyKind").isNone) || kind == "tangibleGoods"
  if !tangible && !digital then return some .territoryUnknown
  let key := if digital then (if (val "serviceUseCountry").isSome then "serviceUseCountry" else "serviceExploitationCountry") else "deliveryCountry"
  if tangible && (val "deliveryCountry").isNone && (val "serviceUseCountries").isNone then return none
  let place := country key
  if place != "TD" && !OutboundDividend.foreignState place then return some .territoryUnknown
  if (EventYear.ofRow year row).isNone || !(val "year").all (fun value => (value.getNat?.toOption) == EventYear.ofRow year row) ||
      !(val "amount").any (·.getNat?.isOk) || (val "serviceUseCountries").isSome ||
      !["customsProcedure", "importVatAmount"].all (fun name => (val name).isNone) || importDefault ||
      !["export", "buyerImported", "imported", "reverseCharge", "forResale"].all (fun name => same name (.bool false)) ||
      !["currency", "invoiceCurrency"].all (fun name => same name (.str "XAF")) ||
      (tangible && (val "destinationCountry").isSome && country "destinationCountry" != place) ||
      (digital && (!(same "multiCountryUse" (.bool false)) || ((val "serviceExploitationCountry").isSome && country "serviceExploitationCountry" != place) ||
        !(same "serviceKind" (.str "automatedDigitalService")) || (val "sub").isSome)) ||
      (tangible && (val "serviceKind").isSome) then return some .territoryUnknown
  if place == "TD" then return none
  if !(same "tdVatCharged" (.bool false)) || !(same "transactionKind" (.str "retailSale")) ||
      !(val "invoiceVatShown").all (·.getBool?.isOk) ||
      (val "invoiceVatAmount").any (fun value => value.getNat?.toOption != some 0 &&
        !(value.getNat?.isOk && OutboundDividend.foreignState (country "invoiceVatCountry"))) ||
      (!(same "invoiceVatShown" (.bool false)) && !OutboundDividend.foreignState (country "invoiceVatCountry")) then return some .territoryUnknown
  return some .foreignSupply

def view (year : Nat) (g : CanonGlobal) : CanonGlobal × List String := Id.run do
  let rows := TaxKernel.K.«consumption».arr g.raw
  if g.entity != .household || !rows.any (fun row => addressed row || motorFuel row || brickLine row || located row) then return (g, [])
  let fallback := ((lineDate? g).bind dateYear?).getD year
  let imported := strList g.raw "importedGoods"
  let mut kept := #[]
  let mut raw := #[]
  let mut messages := #[]
  for (item, index) in g.consumption.zipIdx do
    let row := rows[index]?.getD .null
    let foreignCurrency := (g.raw.getObjVal? TaxKernel.K.«currency».name).toOption.any (· != .str "XAF")
    let outside := if located row && foreignCurrency then some Invoice.territoryUnknown else territory fallback row (imported.contains item.good.name)
    let classified := outside.getD (if brickLine row then (if foreignCurrency then Invoice.ceramicUnknown else brickInvoice fallback row (imported.contains item.good.name)) else
      if motorFuel row && foreignCurrency then Invoice.motorUnknown else classify fallback row (imported.contains item.good.name))
    match classified with
    | .ordinary priced => kept := kept.push item; raw := raw.push priced
    | .foreignSupply => messages := messages.push s!"CGI art. 231 II: basket line {index+1}: goods delivered or digital service used outside Chad; no Chadian VAT on this supply. Foreign tax and later imports are not assessed."
    | .territoryUnknown => messages := messages.push s!"CGI arts. 227/231–233: basket line {index+1} omitted; nature, place of delivery or service use, border or invoice facts do not establish Chadian VAT."
    | .ceramicExempt => messages := messages.push s!"CGI art. 230, 27°: basket line {index+1}: exempt locally manufactured fired brick. No VAT attributed to this domestic consumer purchase."
    | .ceramicUnknown => messages := messages.push s!"CGI art. 230, 27°: basket line {index+1} omitted; product, local manufacture, producer regime for pavers, transaction or invoice facts do not establish the VAT treatment."
    | .motorRetail => messages := messages.push s!"CGI arts. 227 X et 230, 6° : basket line {index+1}: no separate VAT on this domestic motor-fuel retail resale or qualifying pump sale. Upstream tax included in the price is not estimated."
    | .motorUnknown => messages := messages.push s!"CGI arts. 227 X et 230, 6° : basket line {index+1} omitted; fuel, sale stage, domestic final purchase or invoice facts do not establish the applicable VAT treatment."
    | .igl => messages := messages.push s!"CGI art. 229 III–IV: basket line {index+1}: IGL supplier; no separately invoiced VAT on this domestic consumer sale. This does not refund tax in the seller’s costs."
    | .unknown => messages := messages.push s!"CGI art. 229: basket line {index+1} omitted; supplier regime, invoice or domestic final consumer status is undetermined. Tax shown in error and customer self-assessment are not priced."
  return ({ g with consumption := kept.toList, raw := g.raw.setObjVal! TaxKernel.K.«consumption».name (.arr raw) }, messages.toList)

end TdGlobal.RetailRegime
