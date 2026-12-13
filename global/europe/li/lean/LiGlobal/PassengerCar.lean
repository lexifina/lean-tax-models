import LiGlobal.Motorcycle
import TaxKernel.Keys
import LiGlobal.FamilyIds

namespace LiGlobal.PassengerCar
open TaxKernel TaxKernel.Global Lean

private def scope (year : Nat) (kind : TaxKernel.Global.VehicleKind) (raw : Json) : Except String Bool := do
  if !(← Motorcycle.annualTaxable year raw) then return false
  let basis := raw.getObjValD TaxKernel.K.«massBasis».name
  if ![Json.null, .str "registeredGross", .str "gross"].contains basis then throw "registered gross weight, not kerb or unladen mass, is required (Art. 10 Abs. 4)"
  let some weight := (raw.getObjValD TaxKernel.K.«massKg».name).getNat?.toOption | throw "positive registered gross weight in whole kilograms is required (Art. 10, 12)"
  if weight == 0 then throw "positive registered gross weight in whole kilograms is required (Art. 10, 12)"
  if ([.truck, .rigidTruck] : List TaxKernel.Global.VehicleKind).contains kind then
    if weight <= 3500 then throw "ordinary heavy goods truck above 3500 kg not established; light vehicle class required (Art. 12 Abs. 2-3)"
    if ![Json.null, .bool false].contains (raw.getObjValD TaxKernel.K.«articulated».name) ||
        ![Json.null, .str "rigid", .str "rigidTruck"].contains (raw.getObjValD TaxKernel.K.«bodyType».name) ||
        ![Json.null, .str "truck", .str "rigidTruck"].contains (raw.getObjValD TaxKernel.K.«vehicleClass».name) ||
        ["trainWeightKg", "grossTrainWeightKg", "combinationMassKg"].any (fun key => raw.getObjValD key != .null) then
      throw "rigid goods vehicle not established; articulated combination uses train weight (Art. 10 Abs. 2 und 4)"
  if ([.van, .deliveryVan] : List TaxKernel.Global.VehicleKind).contains kind && weight > 3500 then throw "delivery-van class beyond the verified light-goods range; classification under Art. 12 required"
  return true

private def overrides (entity : CanonGlobal) : List (String × String × Except String Bool) :=
  (Motorcycle.records entity).filterMap fun ((vehicle, raw), index) =>
    if !([.car, .van, .deliveryVan, .truck, .rigidTruck] : List TaxKernel.Global.VehicleKind).contains vehicle.kind then none else match scope entity.year vehicle.kind raw with
      | .ok true => none
      | decision => some (s!"vehicle {index + 1} ({vehicle.source})", s!"5200 Motorfahrzeugsteuer: vehicle {index + 1} (", decision)

def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun family =>
      if (family.id != some LiGlobal.FamilyIds.fam5200MotorfahrzeugsteuerAgentX1) then family else
        { family with run := fun args entity previous =>
            let special := overrides entity
            (family.run args entity previous).filter (fun item => !special.any (fun entry => entry.1 == item.event)) ++
              special.filterMap (fun (event, _, decision) => match decision with
                | .ok false => some (flatCharge .useOfGoods "Motorfahrzeugsteuer (befreit)" 0 (event := event)
                    (statute := "Gesetz über die Motorfahrzeugsteuer (LR 641.51), Art. 2-4 (Geltungsbereich und Befreiungen)"))
                | _ => none) }
    unsupported := fun args entity =>
      let special := overrides entity
      (model.unsupported args entity).filter (fun line => !special.any (fun entry => line.startsWith entry.2.1)) ++
        special.filterMap (fun (event, _, decision) => match decision with
          | .error reason => some s!"5200 Motorfahrzeugsteuer: {event}: {reason}" | .ok _ => none) }

end LiGlobal.PassengerCar
