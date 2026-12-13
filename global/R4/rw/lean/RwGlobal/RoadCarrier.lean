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

-- Law n° 027/2022 annex II: goods vehicles « 1 tons 60,000 » ... « 6.5 tons 390,000 » (60 FRW per kg of rated load),
-- « 7 tons 546,000 » ... « 30 tons 2,340,000 » (78 FRW per kg); annex I: « Rwf 12,000 x » places for persons.
def freightPerKgBelow7t : Nat := 60
def freightPerKgFrom7t : Nat := 78
def freightBandKg : Nat := 7000
def perPlace : Nat := 12000

-- provenance: statute (Law n° 027/2022 annex, law/rw_law027_2022.txt: 1 t 60,000; 6.5 t 390,000; 7 t 546,000; 30 t 2,340,000; Bus 40 places 480,000)
theorem anchor_RwGlobal_RoadCarrier_amount :
    1000 * freightPerKgBelow7t = 60000 ∧ 6500 * freightPerKgBelow7t = 390000 ∧ freightBandKg * freightPerKgFrom7t = 546000 ∧
    30000 * freightPerKgFrom7t = 2340000 ∧ perPlace * 40 = 480000 := by
  decide

private def amount (vehicle : Json) : Option Nat := do
  let kind := TaxKernel.K.«vehicleKind».str vehicle
  if freightKinds.contains kind then
    let load ← (field vehicle TaxKernel.K.«payloadKg».name).bind fun value => value.getNat?.toOption
    guard (load ≥ 1000 && load ≤ 30000 && (if load ≤ 10000 then load % 500 == 0 else load % 1000 == 0))
    return load * (if load < freightBandKg then freightPerKgBelow7t else freightPerKgFrom7t)
  if ["minibus", "coaster", "bus", "bus/coaster"].contains kind then
    let seats ← (field vehicle TaxKernel.K.«registeredTransportPlaces».name).bind fun value => value.getNat?.toOption
    let listed : Bool := match kind with
      | "minibus" => [8, 14, 15, 16, 17, 18].contains seats
      | "coaster" => [24, 26, 27, 28, 29, 30].contains seats
      | "bus" => seats == 30 || seats == 40
      | _ => seats == 30
    guard listed
    return perPlace * seats
  match kind with
  | "taxi" => return 88200   -- annex III « Car (Taxi) 88,200 »; « Motorcycle 72,000 »; « Moped 36,000 »; « Hearse/Private ambulance 100,000 »; « Jeep/Loader/Break-down vehicle 307,200 »; « Bulldozer 780,000 »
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

-- provenance: statute (Law n° 027/2022 annex: 4.5 t « 270,000 » = 4500 x 60; 13 t « 1,014,000 » = 13000 x 78; Coaster 27 places 324,000 = 12,000 x 27; Bulldozer 780,000)
#guard (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (4500 : Nat))])) == some 270000
#guard (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (13000 : Nat))])) == some 1014000
#guard (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (7000 : Nat))])) == some 546000
#guard (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (6500 : Nat))])) == some 390000
#guard (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "coaster"), ("registeredTransportPlaces", (27 : Nat))])) == some 324000
#guard (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "taxi")])) == some 88200 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "moped")])) == some 36000
#guard (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "breakdown")])) == some 307200 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "bulldozer")])) == some 780000
-- provenance: statute (Law n° 027/2022 annex I, law/rw_law027_2022.txt lines 3488-3500: « Minibus 8 places: Rwf 12,000 x 8 96,000 » ... « Minibus 18 places 216,000 », « Coaster 24 places 288,000 » ... « Coaster 29 places 348,000 », « Bus/Coaster 30 places 360,000 », « Bus 40 places 480,000 »; only these rows are listed)
-- arithmetic: 12,000 x 8 = 96,000; x14 = 168,000; x15 = 180,000; x16 = 192,000; x17 = 204,000; x18 = 216,000; x24 = 288,000; x26 = 312,000; x28 = 336,000; x29 = 348,000; x30 = 360,000; x40 = 480,000. Unlisted rows (minibus 13, 19; coaster 25, 31; bus 39) give none.
#guard (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "minibus"), ("registeredTransportPlaces", (8 : Nat))])) == some 96000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "minibus"), ("registeredTransportPlaces", (14 : Nat))])) == some 168000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "minibus"), ("registeredTransportPlaces", (15 : Nat))])) == some 180000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "minibus"), ("registeredTransportPlaces", (16 : Nat))])) == some 192000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "minibus"), ("registeredTransportPlaces", (17 : Nat))])) == some 204000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "minibus"), ("registeredTransportPlaces", (18 : Nat))])) == some 216000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "coaster"), ("registeredTransportPlaces", (24 : Nat))])) == some 288000
#guard (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "coaster"), ("registeredTransportPlaces", (26 : Nat))])) == some 312000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "coaster"), ("registeredTransportPlaces", (28 : Nat))])) == some 336000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "coaster"), ("registeredTransportPlaces", (29 : Nat))])) == some 348000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "coaster"), ("registeredTransportPlaces", (30 : Nat))])) == some 360000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "bus"), ("registeredTransportPlaces", (30 : Nat))])) == some 360000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "bus"), ("registeredTransportPlaces", (40 : Nat))])) == some 480000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "bus/coaster"), ("registeredTransportPlaces", (30 : Nat))])) == some 360000
#guard (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "minibus"), ("registeredTransportPlaces", (13 : Nat))])) == none ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "minibus"), ("registeredTransportPlaces", (19 : Nat))])) == none ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "coaster"), ("registeredTransportPlaces", (25 : Nat))])) == none ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "coaster"), ("registeredTransportPlaces", (31 : Nat))])) == none ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "bus"), ("registeredTransportPlaces", (39 : Nat))])) == none ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "bus"), ("registeredTransportPlaces", (41 : Nat))])) == none ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "bus/coaster"), ("registeredTransportPlaces", (40 : Nat))])) == none
-- provenance: statute (Law n° 027/2022 annex II, law/rw_law027_2022.txt lines 3505-3550: rows from « 1 tons 60,000 » by half tons to « 10 tons 780,000 », then by whole tons « 11 tons 858,000 » to « 30 tons 2,340,000 »)
-- arithmetic: 1,000 kg x 60 = 60,000; 1,500 x 60 = 90,000; 9,500 x 78 = 741,000; 10,000 x 78 = 780,000; 11,000 x 78 = 858,000; 30,000 x 78 = 2,340,000. Not a row: 999 kg, 1,250 kg, 10,500 kg, 30,500 kg, 31,000 kg -> none.
#guard (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (1000 : Nat))])) == some 60000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (1500 : Nat))])) == some 90000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (9500 : Nat))])) == some 741000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (10000 : Nat))])) == some 780000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (11000 : Nat))])) == some 858000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (30000 : Nat))])) == some 2340000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "pickup"), ("payloadKg", (1500 : Nat))])) == some 90000
#guard (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (500 : Nat))])) == none ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (999 : Nat))])) == none ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (1250 : Nat))])) == none ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (10500 : Nat))])) == none ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (30500 : Nat))])) == none ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "truck"), ("payloadKg", (31000 : Nat))])) == none
-- provenance: statute (Law n° 027/2022 annex III, law/rw_law027_2022.txt: « Motorcycle 72,000 »; « Corbillard/Ambulance privée 100.000 »; « Jeep/Chargeuse/Breakdown 307.200 »)
#guard (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "motorcycleOtherThanMoped")])) == some 72000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "privateAmbulance")])) == some 100000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "hearse")])) == some 100000 ∧ (RwGlobal.RoadCarrier.amount (Json.mkObj [("vehicleKind", "loader")])) == some 307200

end RwGlobal.RoadCarrier

