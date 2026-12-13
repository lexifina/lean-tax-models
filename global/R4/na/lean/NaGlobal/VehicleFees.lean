import NaGlobal.Vehicle
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace NaGlobal.VehicleFees
open Lean TaxKernel TaxKernel.Global

def preMotor : List (Int × Int) := [(750,528),(1000,744),(1250,804),(1500,852),(2000,996),(3000,1656)]
def preTrailer : List (Int × Int) := [(1000,300),(2000,816),(3000,1476)]
def postMotor : List (Int × Int) :=
  [(750,576),(1000,816),(1250,876),(1500,936),(2000,1092),(3000,1812),(4000,3324),(5000,5064),
   (6000,12240),(7000,17124),(8000,21840),(9000,27912),(10000,34464),(11000,41952),(12000,50604),
   (12500,58920),(13000,62472),(13500,66024),(14000,69540),(14500,73092),(15000,76500),
   (15500,80040),(16000,83580),(16500,87120),(17000,90588),(17500,94092),(18000,97620),
   (18500,101148),(19000,104724),(19500,108240),(20000,111720)]
def postTrailer : List (Int × Int) :=
  [(1000,324),(2000,888),(3000,1620),(4000,6864),(5000,7584),(6000,13776),(7000,17088),
   (8000,19596),(9000,27996),(10000,31500),(11000,36252),(12000,41184),(12500,44028),
   (13000,46704),(13500,49836),(14000,52692),(14500,55548),(15000,58440),(15500,61320),
   (16000,64176),(16500,67128),(17000,69984),(17500,72900),(18000,75648),(18500,78588),
   (19000,81480),(19500,84288),(20000,87252)]

def band (rows : List (Int × Int)) (mass : Int) (increment : Int) : Except String Int := do
  if mass < 0 then throw "tare in kilograms not stated"
  if let some entry := rows.find? (fun entry => mass ≤ entry.1) then return entry.2
  if increment == 0 then throw "tare outside the bands printed in the applicable Annexure B"
  let some last := rows.getLast? | throw "no applicable band"
  if (mass - last.1) % 500 != 0 then throw "tare exceeds the final band by a partial 500 kg; rounding not established"
  return last.2 + (mass - last.1) / 500 * increment

def records (input : CanonGlobal) : List Json :=
  (input.assets.zipIdx.filterMap fun (asset, index) => if asset.kind == .vehicle then some (assetJson input index) else none) ++
    (if input.entity == .company then (TaxKernel.K.«vehicles».arr (input.raw.getObjValD TaxKernel.K.«company».name)).toList else [])

def newerTariff (input : CanonGlobal) (record : Json) : Except String Bool := do
  let date := TaxKernel.K.«licenceRenewalDate».str record (TaxKernel.K.«date».str input.raw)
  if date == "" then
    if input.year == 2025 then return false
    throw "renewal date not given for a year with two schedules"
  let some (year, month, _) := isoYmd? date | throw "invalid renewal date"
  if year != input.year then throw "renewal date does not belong to the selected annual key"
  return year == 2026 && month ≥ 8

def rate (input : CanonGlobal) (vehicle : Vehicle) (record : Json) : Except String (Int × String) := do
  if !["", "NA"].contains (TaxKernel.K.«registrationCountry».str record) then throw "not a vehicle registered in Namibia; foreign entry is a separate event"
  let recent ← newerTariff input record
  let statute := if recent then "GN 557/2026 (GG 8985), from 1 August 2026" else "GN 191/2023 (GG 8074), from 1 May 2023"
  let kind := TaxKernel.K.«vehicleKind».str record (TaxKernel.K.«kind».str record)
  let kind ← if kind == "caravan" then
    match (record.getObjValD TaxKernel.K.«selfPropelled».name).getBool? with
    | .ok true => pure "selfPropelledCaravan"
    | .ok false => pure "towedCaravan"
    | _ => throw "self-propelled or towed caravan not stated"
    else pure kind
  let (amount, item) ← match kind with
    | "motorcycle" | "tricycle" | "quadricycle" | "quadraCycle" => pure (if recent then 372 else 348, "1(a)")
    | "car" | "truck" | "bus" | "van" | "motorhome" | "selfPropelledCaravan" | "selfPropelledVehicle" => do
      let amount ← band (if recent then postMotor else preMotor) vehicle.massKg (if recent then 3504 else 0)
      pure (amount, "1(b)")
    | "trailer" | "semiTrailer" => do
      let amount ← band (if recent then postTrailer else preTrailer) vehicle.massKg (if recent then 2784 else 0)
      pure (amount, "1(c)")
    | "towedCaravan" => pure (if recent then 480 else 444, "1(d)")
    | _ => throw "vehicle class under Annexure B not stated or not classified"
  return (amount, "Road Fund Administration Act 18/1999 s. 18(1)(c); GN 70/2007 Annexure B " ++ item ++ " as substituted by " ++ statute)

def charges (input : CanonGlobal) : List Charge :=
  (input.vehicles.zip (records input)).zipIdx.filterMap fun ((vehicle, record), index) =>
    match rate input vehicle record with
    | .ok (amount, statute) => some (charge .useOfGoods "Annual motor vehicle licence fee" 0 id (fun _ => amount)
        (event := s!"vehicle {index + 1} ({vehicle.source})") (statute := statute))
    | .error _ => none

def family (original : Family) : Family :=
  if original.id != some NaGlobal.FamilyIds.fam5200VehicleLicenceFees then original else
    { original with run := fun _ input _ => charges input }

def model (original : GlobalModel) : GlobalModel :=
  { original with families := original.families.map family, unsupported := fun args input =>
      let previous := original.unsupported args input
      if input.vehicles.isEmpty then previous else
        let current := (input.vehicles.zip (records input)).zipIdx.filterMap fun ((vehicle, record), index) =>
          match rate input vehicle record with
          | .ok _ => none
          | .error why => some s!"5200 licence fee: vehicle {index + 1} ({vehicle.source}): {why}; not computed"
        (previous.filter fun note => !note.startsWith "5200 licence fee") ++ current }

def dated (models : DatedModel) : DatedModel :=
  { base := model models.base, years := models.years.map fun entry => if (toString entry.year) == "2026" then model entry else entry }

end NaGlobal.VehicleFees
