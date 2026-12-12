import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace RwGlobal.RoadCarrier
open Lean TaxKernel TaxKernel.Global

inductive Decision where
  | outside
  | incomplete (reason : String)
  | actual
  | flat (vehicles amount : Nat)

private def field (record : Json) (key : String) := (record.getObjVal? key).toOption

private def neutral (value : Json) : Bool :=
  value == toJson (0 : Nat) || value == Json.bool false || value == Json.arr #[] || value == Json.str ""

private def fields (record : Json) (accept : String → Json → Bool) : Bool :=
  match record with
  | .obj entries => entries.toList.all fun (key, value) => accept key value
  | _ => false

private def sellerKind (sale : Json) : Bool :=
  TaxKernel.K.«good».str sale == "transport" &&
    ["domesticLicensedTaxiFare", "domesticOrdinaryRoadFreight", "domesticHouseholdRemovals"].contains (TaxKernel.K.«sub».str sale)

private def receipt (year : String) (sale : Json) : Option Nat := do
  guard (sellerKind sale && fields sale fun key value =>
    if key == "date" then value.getStr?.toOption.any fun date => validDate date && dateYear? date == year.toNat?
    else if key == "export" then value == Json.bool false
    else ["good", "sub", "net"].contains key)
  let net ← (field sale TaxKernel.K.«net».name).bind fun value => value.getNat?.toOption
  guard (net > 0)
  return net

private def onlyDomestic (year : String) (entity : CanonGlobal) (company : Json) : Bool :=
  (fields entity.raw fun key value => ["id", "entity", "schema", "year", "date", "company", "consumption"].contains key || neutral value) &&
    fields company fun key value =>
      if ["resident", "taxResident"].contains key then value == Json.bool true
      else if key == "accountingPeriodMonths" then value == toJson (12 : Nat) || value == toJson (0 : Nat)
      else if key == "businessYearStart" then value == Json.str "" || value == Json.str (year ++ "-01-01")
      else if key == "lossesForward" then value.getNat?.isOk
      else if key == "profit" then value.getInt?.isOk
      else ["sector", "sales", "turnover", "rwRealRegimeCitReturnYear", "vehicles", "turnoverRegime", "payroll", "employees",
            "paymentsAbroad", "inputs", "consumptionTaxRegistered", "vatRegistered"].contains key || neutral value

private def freightKinds := ["truck", "pickup"]

private def amount (vehicle : Json) : Option Nat := do
  let kind := TaxKernel.K.«vehicleKind».str vehicle
  if freightKinds.contains kind then
    let load ← (field vehicle TaxKernel.K.«payloadKg».name).bind fun value => value.getNat?.toOption
    guard (load ≥ 1000 && load ≤ 30000 && (if load ≤ 10000 then load % 500 == 0 else load % 1000 == 0))
    return load * (if load < 7000 then 60 else 78)
  if ["minibus", "coaster", "bus", "bus/coaster"].contains kind then
    let seats ← (field vehicle TaxKernel.K.«registeredTransportPlaces».name).bind fun value => value.getNat?.toOption
    let listed : Bool := match kind with
      | "minibus" => [8, 14, 15, 16, 17, 18].contains seats
      | "coaster" => [24, 26, 27, 28, 29, 30].contains seats
      | "bus" => seats == 30 || seats == 40
      | _ => seats == 30
    guard listed
    return 12000 * seats
  match kind with
  | "taxi" => return 88200
  | "motorcycleOtherThanMoped" => return 72000
  | "moped" => return 36000
  | "privateAmbulance" | "hearse" => return 100000
  | "breakdown" | "loader" => return 307200
  | "bulldozer" => return 780000
  | _ => none

private def domesticUnit (vehicle : Json) : Bool :=
  TaxKernel.K.«situs».str vehicle == "RW" && fields vehicle fun key value =>
    if key == "transportUse" then value == Json.str "domesticCarriageForReward"
    else ["situs", "vehicleKind", "seats", "registeredTransportPlaces", "payloadKg", "massKg", "value", "fuel", "engineCcm", "engineKw", "firstRegYear",
          "firstRegDate", "registeredThisYear", "months", "heldFrom", "heldTo", "commercialUseFrom", "commercialUseTo"].contains key

private def operated (year : String) (vehicle : Json) : Bool :=
  let start := year ++ "-01-01"
  let finish := year ++ "-12-31"
  let since := TaxKernel.K.«commercialUseFrom».str vehicle
  let prior := fun (value : Json) => value.getStr?.toOption.any fun date => validDate date && date < start
  let throughYear := fun (value : Json) => value.getStr?.toOption.any fun date => date.isEmpty || (validDate date && date ≥ finish)
  TaxKernel.K.«transportUse».str vehicle == "domesticCarriageForReward" && validDate since && since < start &&
    (field vehicle TaxKernel.K.«months».name).all (· == toJson (12 : Nat)) && (field vehicle TaxKernel.K.«registeredThisYear».name).all (· == Json.bool false) &&
    (field vehicle TaxKernel.K.«firstRegYear».name).all (fun value => value.getNat?.toOption.any fun previous => previous > 0 && previous < year.toNat?.getD 0) &&
    (field vehicle TaxKernel.K.«heldFrom».name).all (fun value => prior value && TaxKernel.K.«heldFrom».str vehicle ≤ since) &&
    (field vehicle TaxKernel.K.«firstRegDate».name).all (fun value => prior value && TaxKernel.K.«firstRegDate».str vehicle ≤ since) &&
    (field vehicle TaxKernel.K.«heldTo».name).all throughYear && (field vehicle TaxKernel.K.«commercialUseTo».name).all throughYear

private def consistent (sales fleet : List Json) : Bool :=
  let canEarn := fun (sale vehicle : Json) =>
    if TaxKernel.K.«sub».str sale == "domesticLicensedTaxiFare" then TaxKernel.K.«vehicleKind».str vehicle == "taxi"
    else freightKinds.contains (TaxKernel.K.«vehicleKind».str vehicle)
  sales.isEmpty || (sales.all (fun sale => fleet.any (canEarn sale)) && fleet.all fun vehicle => sales.any (fun sale => canEarn sale vehicle))

def assess (year : String) (entity : CanonGlobal) (company : Json) : Decision := Id.run do
  let sector := TaxKernel.K.«sector».str company
  let sales := (TaxKernel.K.«sales».arr company).toList
  if sector != "roadTransport" && !(["", "general"].contains sector && sales.any sellerKind) then return .outside
  if !(field company TaxKernel.K.«sector».name).all (fun value => value.getStr?.isOk) then return .incomplete "invalid activity description"
  if !onlyDomestic year entity company then return .incomplete "the operator has other activities, adjustments, residence or an unsupported accounting period"
  if !(field company TaxKernel.K.«sales».name).all (fun value => value.getArr?.isOk) then return .incomplete "the sales ledger is not an array"
  let some amounts := sales.mapM (receipt year) | return .incomplete "the annual ledger contains mixed, foreign, out-of-period or unidentified receipts"
  let stated := field company TaxKernel.K.«turnover».name
  let total := stated.bind fun value => value.getNat?.toOption
  if (stated.isSome && total.isNone) || (!sales.isEmpty && total != some amounts.sum) then return .incomplete "annual turnover is invalid or does not reconcile to the itemised receipts"
  if !(field company TaxKernel.K.«turnoverRegime».name).all (· == Json.bool false) then return .incomplete "a turnover-method selection conflicts with the road-carriage activity"
  if !(field company TaxKernel.K.«vehicles».name).all (fun value => value.getArr?.isOk) then return .incomplete "the operating inventory is not an array"
  let fleet := (TaxKernel.K.«vehicles».arr company).toList
  if !fleet.all domesticUnit then return .incomplete "the fleet includes another activity, foreign situs or unidentified vehicle facts"
  let filed := field company TaxKernel.K.«rwRealRegimeCitReturnYear».name
  if filed.isSome && filed != some (toJson (0 : Nat)) then
    if sales.isEmpty && !(fleet.any fun vehicle => TaxKernel.K.«transportUse».str vehicle == "domesticCarriageForReward") then return .incomplete "no domestic operating activity is identified for the stated return"
    if (filed.bind fun value => value.getNat?.toOption) != year.toNat? || !(field company TaxKernel.K.«profit».name).any (fun value => value.getInt?.isOk) then
      return .incomplete "the actual-profit filing is not for this year or lacks annual profit"
    return .actual
  if (total.getD amounts.sum) == 0 || fleet.isEmpty then return .incomplete "positive annual carriage receipts and an operating fleet are needed; holding a vehicle is not carriage"
  if !fleet.all (operated year) || !consistent sales fleet then return .incomplete "established full-year commercial use and its connection to the reported service are not determined for every vehicle"
  let some tariffs := fleet.mapM amount | return .incomplete "the class, seats or rated payload is not an identified annual annex row"
  return .flat fleet.length tariffs.sum

end RwGlobal.RoadCarrier
