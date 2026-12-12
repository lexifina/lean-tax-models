import TaxKernel.Global2.Vehicle
import TaxKernel.Global2.Property
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SbGlobal.VehicleLicence
open TaxKernel TaxKernel.Global

def vehicleRecords (entity : CanonGlobal) : List (String × Lean.Json) :=
  (entity.assets.zipIdx.filterMap fun (asset, index) =>
    if asset.kind == .vehicle then some (s!"asset {index + 1}", assetJson entity index) else none) ++
  (if entity.entity == .company then
    ((arrField ((TaxKernel.K.«company».propVal entity.raw).getD Lean.Json.null) "vehicles").toList.zipIdx.map fun
      (vehicle, index) => (s!"company vehicle {index + 1}", vehicle))
   else [])

def positiveWhole (value : Option Lean.Json) : Option Int := do
  let .num number ← value | none
  let units := (10 : Int) ^ number.exponent
  if number.mantissa > 0 && number.mantissa % units == 0 then some (number.mantissa / units) else none

private def passengerLicenceClasses : List String :=
  ["heavyPublicServiceVehicle", "lightPublicServiceBus", "publicServiceTaxi", "otherLightPublicServiceVehicle"]

private def passengerAnnualFee (vehicle : Lean.Json) (vehicleClass : String) : Except String (Int × String) := do
  let some seats := positiveWhole (TaxKernel.K.«licenceSeats».propVal vehicle)
    | throw "positive whole seating capacity from the approved licence required"
  if 13 ≤ seats && seats ≤ 26 then throw "annual public service licence classification for 13–26 seats not resolved"
  if vehicleClass == "heavyPublicServiceVehicle" then
    if seats > 26 then return (3438, "1(a)") else throw "heavy public service annual tariff requires more than 26 seats"
  if seats > 12 then throw "light public service annual tariff requires approved light classification and no more than 12 seats"
  let item := match vehicleClass with
    | "lightPublicServiceBus" => "1(b)(ii)"
    | "publicServiceTaxi" => "1(b)(iii)"
    | _ => "1(b)(iv)"
  return (1375, item)

def licenceOn (entity : CanonGlobal) (event : String) (vehicle : Lean.Json) : Except String (Option Charge) := do
  if TaxKernel.K.«licenceCountry».str vehicle != "SB" then throw "Solomon Islands licensing jurisdiction not established"
  match TaxKernel.K.«licenceFeeExempt».readFlag vehicle, TaxKernel.K.«sbGovernmentOwned».readFlag vehicle with
  | .bad _, _ => throw "licenceFeeExempt must be a boolean"
  | _, .bad _ => throw "sbGovernmentOwned must be a boolean"
  | .flag true, _ | _, .flag true => return none
  | _, _ => pure ()
  let vehicleClass := TaxKernel.K.«sbVehicleClass».str vehicle
  if vehicleClass == "invalidCarriage" then return none
  let isPassenger := passengerLicenceClasses.contains vehicleClass
  if !isPassenger && !["privateMotorCar", "motorCycle", "motorTractor", "trailer", "goodsVehicle", "trackedGoodsVehicle"].contains vehicleClass then
    throw "supported statutory road vehicle licence class required"
  if !["issue", "renewal"].contains (TaxKernel.K.«licenceEvent».str vehicle) then
    throw "an ordinary licence issue or renewal required"
  if positiveWhole (TaxKernel.K.«licenceMonths».propVal vehicle) != some 12 then
    throw "only twelve-month licences are computed"
  let some (year, _, day) := isoYmd? (TaxKernel.K.«licenceStart».str vehicle)
    | throw "licence start date required"
  if year != entity.year || day != 1 then throw "licence must start on the first of a month in the rule year"
  let (amount, scheduleItem) ← if isPassenger then passengerAnnualFee vehicle vehicleClass else match vehicleClass with
    | "motorTractor" => pure (413, "1(e)")
    | "trailer" => pure (344, "1(f)")
    | "trackedGoodsVehicle" => pure (6875, "1(c)(ii)")
    | "goodsVehicle" => do
      let some (.num weight) := TaxKernel.K.«licenceUnladenWeightTons».propVal vehicle
        | throw "positive unladen licence weight in statutory tons required"
      if weight.mantissa ≤ 0 then throw "positive unladen licence weight in statutory tons required"
      let units := (10 : Int) ^ weight.exponent
      if 2 * weight.mantissa ≤ 7 * units then pure (1375, "1(d)(i)")
      else if 2 * weight.mantissa ≤ 15 * units then pure (2750, "1(d)(ii)")
      else pure (6875, "1(c)(i)")
    | _ => do
      let some displacement := positiveWhole ((TaxKernel.K.«engineCcm».propVal vehicle).orElse fun _ => TaxKernel.K.«engineCc».propVal vehicle)
        | throw "positive whole cylinder capacity in cc required"
      if vehicleClass == "motorCycle" then pure ((if displacement ≤ 250 then 206 else 344), "1(g) or 1(i)") else
        if displacement ≤ 2000 then pure (825, "1(g) or 1(i)") else do
          let some (.num weight) := TaxKernel.K.«licenceWeightTons».propVal vehicle
            | throw "statutory licence weight in tons required above 2,000 cc"
          let units := (10 : Int) ^ weight.exponent
          if weight.mantissa ≤ 0 then throw "statutory licence weight in tons required above 2,000 cc"
          if 2 * weight.mantissa > 7 * units then throw "no private motor car tariff modelled above 3.5 statutory tons"
          pure (1375, "1(g) or 1(i)")
  return some (flatCharge .useOfGoods "Annual road vehicle licence" amount (event := event) (base := 0)
    (statute := s!"Road Transport Act (Cap. 131) ss. 7–10; Road Transport Regulations reg. 4, First Schedule {scheduleItem} as substituted by L.N. 13/2014 reg. 16; {entity.year}"))

def assessments (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  (vehicleRecords entity).map fun (event, vehicle) =>
    (licenceOn entity event vehicle).mapError fun why => event ++ ": " ++ why

def family : Family :=
  { name := "5200 road vehicle licence", covers := [.useOfGoods], run := fun _ entity _ =>
      (assessments entity).filterMap fun result => match result with | .ok line => line | .error _ => none }

def withLicence (model : GlobalModel) : GlobalModel :=
  { model.withFamily family with unsupported := fun args entity => model.unsupported args entity ++
      (assessments entity).filterMap (fun result => match result with
        | .error why => some ("Road vehicle licence not modelled: " ++ why ++ " (Cap. 131; Road Transport Regulations)")
        | .ok _ => none) }

partial def runLines (select : String → DatedModel) (args : List String) (lawDate : Option String)
    (input output : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  let clean := line.trimAscii.toString
  if !clean.isEmpty then
    output.putStrLn (TaxKernel.Global.withUnknownInputs clean (guardLine lawDate (fun checked =>
      let selected := select checked
      yearsLine selected.base selected.forYear args lawDate checked) (TaxKernel.Global.aliasLine clean)))
  runLines select args lawDate input output

def datedScopedMain (legacy : List String → IO UInt32) (ordinary : DatedModel)
    (hasMunicipal : CanonGlobal → Bool) (withMunicipal : GlobalModel → GlobalModel)
    (args : List String) : IO UInt32 := do
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  if !args.contains "--global" || rest.contains "--version" || rest.contains "--years" then
    return ← datedMain legacy ordinary args
  let wrap := fun (base : DatedModel) (extend : GlobalModel → GlobalModel) =>
    { base with base := extend base.base, years := base.years.map extend }
  let licensed := wrap ordinary withLicence
  let municipal := wrap ordinary withMunicipal
  let both := wrap licensed withMunicipal
  let select := fun line => match (Lean.Json.parse line).bind parseGlobal with
    | .ok entity =>
      if (vehicleRecords entity).isEmpty then
        if hasMunicipal entity then municipal else ordinary
      else if hasMunicipal entity then both else licensed
    | .error _ => ordinary
  let output ← IO.getStdout
  runLines select rest lawDate (← IO.getStdin) output
  output.flush
  return 0

end SbGlobal.VehicleLicence
