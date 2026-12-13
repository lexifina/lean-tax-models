import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import LiGlobal.FamilyIds

namespace LiGlobal.Motorcycle
open TaxKernel TaxKernel.Global Lean

private def provision := "Gesetz über die Motorfahrzeugsteuer (LR 641.51), Art. 2-7, 10 Abs. 1 und 11"

private def allowed (raw : Json) (key : String) (values : List Json) : Bool :=
  let value := raw.getObjValD key
  value == .null || values.contains value

private def dateNumber (raw : Json) (key : String) : Except String (Option Nat) := do
  if raw.getObjValD key == .null then return none
  let some (year, month, day) := isoYmd? (strField raw key) | throw s!"{key}: valid date needed"
  return some (dayOrd year month day)

def annualTaxable (year : Nat) (raw : Json) : Except String Bool := do
  if !allowed raw "plateType" [.str "ordinary"] || raw.getObjValD TaxKernel.K.«sharedPlateGroup».name != .null then
    throw "day, collective or shared plates require their own assessment (Art. 14-17)"
  if raw.getObjValD TaxKernel.K.«publicRoadUse».name == .bool false || raw.getObjValD TaxKernel.K.«isRegisteredKeeper».name == .bool false then return false
  if !allowed raw "publicRoadUse" [.bool true] || !allowed raw "isRegisteredKeeper" [.bool true] then throw "public-road use or registered keeper not established (Art. 2-3)"
  if !allowed raw "registrationCountry" [.str "LI"] || !allowed raw "foreign" [.bool false] then throw "LI licence/plate obligation and its start not established (Art. 3 Abs. 2)"
  if !allowed raw "vehicleUse" [.str "ordinary", .str "private", .str "business"] ||
      !allowed raw "disabilityRemissionRequested" [.bool false] || !allowed raw "disabilityRemissionGranted" [.bool false] ||
      !allowed raw "vehicleOwnerClass" [.str "ordinary"] || !allowed raw "noPlatesRequired" [.bool false] then
    throw "special vehicle status or individually granted remission requires assessment (Art. 4-5)"
  let fuel := TaxKernel.K.«fuel».str raw
  if ["electric", "solar", "hybrid", "pluginHybrid", "cng"].contains fuel then return false
  if !["petrol", "gasoline", "diesel", "lpg"].contains fuel then throw "propulsion not classified under Art. 4 Bst. d-e"
  let first := dayOrd year 1 1
  let last := dayOrd year 12 31
  for key in ["heldFrom", "plateIssuedOn", "firstRegDate"] do
    let beginning ← dateNumber raw key
    if beginning.any (· > first) then throw "ordinary full plate year not established (Art. 6-7)"
  for key in ["heldTo", "plateReturnedOn"] do
    let ending ← dateNumber raw key
    if ending.any (· < last) then throw "ordinary full plate year not established (Art. 6-7)"
  if !allowed raw "months" [toJson (12 : Nat)] then throw "months held do not establish the plate days (Art. 6-7)"
  if !allowed raw "registeredThisYear" [.bool true, .bool false] then throw "first registration not established (Art. 6)"
  let rawYear := raw.getObjValD TaxKernel.K.«firstRegYear».name
  let regYear := rawYear.getNat?.toOption
  if rawYear != .null && (regYear.isNone || regYear.any (· > year)) then throw "first registration outside the assessment year or invalid"
  if regYear.any (· == year) || TaxKernel.K.«registeredThisYear».bool raw then
    if (← dateNumber raw "firstRegDate") != some first then throw "first registration inside the year: plate issue date not established (Art. 6)"
  return true

private def assessment (year : Nat) (raw : Json) (event : String) : Except String Charge := do
  let title := "Motorfahrzeugsteuer (Motorrad)"
  if !(← annualTaxable year raw) then return flatCharge .useOfGoods title 0 (event := event) (statute := provision)
  let capacity := raw.getObjValD TaxKernel.K.«engineCcm».name
  let alias := raw.getObjValD TaxKernel.K.«engineCc».name
  if capacity != .null && alias != .null && capacity != alias then throw "conflicting engine displacement"
  let some cc := (if capacity == .null then alias else capacity).getNat?.toOption | throw "positive engine displacement in cm³ not established (Art. 10-11)"
  if cc == 0 then throw "positive engine displacement in cm³ not established (Art. 10-11)"
  return charge .useOfGoods title cc (fun units => ((units + 99) / 100) * 100)
    (fun rounded => divR .halfUp (4565 + 1140 * (rounded / 100)) 100) (event := event) (statute := provision)

def records (entity : CanonGlobal) : List ((Vehicle × Json) × Nat) :=
  let rawAssets := entity.assets.zipIdx.filterMap fun (asset, index) => if asset.kind == .vehicle then some (assetJson entity index) else none
  let companyRecords := if entity.entity == .company then (TaxKernel.K.«vehicles».arr (entity.raw.getObjValD TaxKernel.K.«company».name)).toList else []
  (entity.vehicles.zip (rawAssets ++ companyRecords)).zipIdx

private def results (entity : CanonGlobal) : List (String × String × Except String Charge) :=
  (records entity).filterMap fun ((vehicle, raw), index) =>
    if !([.motorcycle, .smallMotorcycle] : List TaxKernel.Global.VehicleKind).contains vehicle.kind then none else
      let event := s!"vehicle {index + 1} ({vehicle.source})"
      some (event, s!"5200 Motorfahrzeugsteuer: vehicle {index + 1} (", assessment entity.year raw event)

def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun family =>
      if (family.id != some LiGlobal.FamilyIds.fam5200MotorfahrzeugsteuerAgentX1) then family else
        { family with run := fun args entity previous =>
            let selected := results entity
            (family.run args entity previous).filter (fun item => !selected.any (fun entry => entry.1 == item.event)) ++
              selected.filterMap (fun entry => entry.2.2.toOption) }
    unsupported := fun args entity =>
      let selected := results entity
      (model.unsupported args entity).filter (fun line => !selected.any (fun entry => line.startsWith entry.2.1)) ++
        selected.filterMap (fun (event, _, outcome) => match outcome with
          | .ok _ => none | .error reason => some s!"5200 Motorfahrzeugsteuer: {event}: {reason}") }

end LiGlobal.Motorcycle
