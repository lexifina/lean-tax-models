/-
L057 (reviewer D9 2026-12-12): the vehicle kind, typed. `Vehicle.kind` and `VehicleTax.kinds` (TaxKernel.Global2.Vehicle)
were Strings matched between the input and the tables by their text. The declared kinds are every kind a model's tables or
rules named on 2026-12-12; `otherVehicle` is the input text `"other"`, which some tables rate; `other` keeps any other text
as given, for the report: it is none of the kinds a rule names (`kinds`, `== .car`), so no kind rule meets it by its text,
and the line's `"assumedInputs"` names it (`LineGuard.vehicleKindNotes`, `kindNote_reported`). `ofString` / `text`
round-trip every text (`text_ofString`); a table may still write a kind as text through the coercion, read by `ofString`.
-/

namespace TaxKernel.Global

inductive VehicleKind where
  | car | motorcycle | truck | bus | van | trailer | tractor | tricycle
  | quadricycle | scooter | stationWagon | semiTrailerTractor | pickupSingleCab | pickup | caravan | taxi
  | rigidTruck | minibus | microbus | deliveryVan | coach | moped | machinery | lorry
  | forklift | excavator | bulldozer | boat | aircraft | animalDrawn | bicycle
  /-- the per-country kinds the models name (BR AD CN BD SB CU LI BG CO AU ML SR, 2026-12-12) -/
  | ambulance | autoRickshaw | autorickshaw | ciclomotor | coaster | commercial | crane
  | earthmoving | goodsVehicle | heavyEquipment | hearse | humanHauler | largeBus | lightTruck
  | locomotive | lowSpeedCargo | mediumBus | motocicleta | motoneta | motorCycle | motorTractor
  | passenger | passengerCar | pickupVan | primeMover | privateMotorCar | quadriciclo | rail
  | railVehicle | smallMotorcycle | snowmobile | special | specialOperation | suv | tankLorry
  | trackedGoodsVehicle | tram | triciclo | ute | wheelSpecial
  | otherVehicle
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def VehicleKind.ofString : String → VehicleKind
  | "car" => .car
  | "motorcycle" => .motorcycle
  | "truck" => .truck
  | "bus" => .bus
  | "van" => .van
  | "trailer" => .trailer
  | "tractor" => .tractor
  | "tricycle" => .tricycle
  | "quadricycle" => .quadricycle
  | "scooter" => .scooter
  | "stationWagon" => .stationWagon
  | "semiTrailerTractor" => .semiTrailerTractor
  | "pickupSingleCab" => .pickupSingleCab
  | "pickup" => .pickup
  | "caravan" => .caravan
  | "taxi" => .taxi
  | "rigidTruck" => .rigidTruck
  | "minibus" => .minibus
  | "microbus" => .microbus
  | "deliveryVan" => .deliveryVan
  | "coach" => .coach
  | "moped" => .moped
  | "machinery" => .machinery
  | "lorry" => .lorry
  | "forklift" => .forklift
  | "excavator" => .excavator
  | "bulldozer" => .bulldozer
  | "boat" => .boat
  | "aircraft" => .aircraft
  | "animalDrawn" => .animalDrawn
  | "bicycle" => .bicycle
  | "ambulance" => .ambulance
  | "autoRickshaw" => .autoRickshaw
  | "autorickshaw" => .autorickshaw
  | "ciclomotor" => .ciclomotor
  | "coaster" => .coaster
  | "commercial" => .commercial
  | "crane" => .crane
  | "earthmoving" => .earthmoving
  | "goodsVehicle" => .goodsVehicle
  | "heavyEquipment" => .heavyEquipment
  | "hearse" => .hearse
  | "humanHauler" => .humanHauler
  | "largeBus" => .largeBus
  | "lightTruck" => .lightTruck
  | "locomotive" => .locomotive
  | "lowSpeedCargo" => .lowSpeedCargo
  | "mediumBus" => .mediumBus
  | "motocicleta" => .motocicleta
  | "motoneta" => .motoneta
  | "motorCycle" => .motorCycle
  | "motorTractor" => .motorTractor
  | "passenger" => .passenger
  | "passengerCar" => .passengerCar
  | "pickupVan" => .pickupVan
  | "primeMover" => .primeMover
  | "privateMotorCar" => .privateMotorCar
  | "quadriciclo" => .quadriciclo
  | "rail" => .rail
  | "railVehicle" => .railVehicle
  | "smallMotorcycle" => .smallMotorcycle
  | "snowmobile" => .snowmobile
  | "special" => .special
  | "specialOperation" => .specialOperation
  | "suv" => .suv
  | "tankLorry" => .tankLorry
  | "trackedGoodsVehicle" => .trackedGoodsVehicle
  | "tram" => .tram
  | "triciclo" => .triciclo
  | "ute" => .ute
  | "wheelSpecial" => .wheelSpecial
  | "other" => .otherVehicle
  | s => .other s

def VehicleKind.text : VehicleKind → String
  | .car => "car"
  | .motorcycle => "motorcycle"
  | .truck => "truck"
  | .bus => "bus"
  | .van => "van"
  | .trailer => "trailer"
  | .tractor => "tractor"
  | .tricycle => "tricycle"
  | .quadricycle => "quadricycle"
  | .scooter => "scooter"
  | .stationWagon => "stationWagon"
  | .semiTrailerTractor => "semiTrailerTractor"
  | .pickupSingleCab => "pickupSingleCab"
  | .pickup => "pickup"
  | .caravan => "caravan"
  | .taxi => "taxi"
  | .rigidTruck => "rigidTruck"
  | .minibus => "minibus"
  | .microbus => "microbus"
  | .deliveryVan => "deliveryVan"
  | .coach => "coach"
  | .moped => "moped"
  | .machinery => "machinery"
  | .lorry => "lorry"
  | .forklift => "forklift"
  | .excavator => "excavator"
  | .bulldozer => "bulldozer"
  | .boat => "boat"
  | .aircraft => "aircraft"
  | .animalDrawn => "animalDrawn"
  | .bicycle => "bicycle"
  | .ambulance => "ambulance"
  | .autoRickshaw => "autoRickshaw"
  | .autorickshaw => "autorickshaw"
  | .ciclomotor => "ciclomotor"
  | .coaster => "coaster"
  | .commercial => "commercial"
  | .crane => "crane"
  | .earthmoving => "earthmoving"
  | .goodsVehicle => "goodsVehicle"
  | .heavyEquipment => "heavyEquipment"
  | .hearse => "hearse"
  | .humanHauler => "humanHauler"
  | .largeBus => "largeBus"
  | .lightTruck => "lightTruck"
  | .locomotive => "locomotive"
  | .lowSpeedCargo => "lowSpeedCargo"
  | .mediumBus => "mediumBus"
  | .motocicleta => "motocicleta"
  | .motoneta => "motoneta"
  | .motorCycle => "motorCycle"
  | .motorTractor => "motorTractor"
  | .passenger => "passenger"
  | .passengerCar => "passengerCar"
  | .pickupVan => "pickupVan"
  | .primeMover => "primeMover"
  | .privateMotorCar => "privateMotorCar"
  | .quadriciclo => "quadriciclo"
  | .rail => "rail"
  | .railVehicle => "railVehicle"
  | .smallMotorcycle => "smallMotorcycle"
  | .snowmobile => "snowmobile"
  | .special => "special"
  | .specialOperation => "specialOperation"
  | .suv => "suv"
  | .tankLorry => "tankLorry"
  | .trackedGoodsVehicle => "trackedGoodsVehicle"
  | .tram => "tram"
  | .triciclo => "triciclo"
  | .ute => "ute"
  | .wheelSpecial => "wheelSpecial"
  | .otherVehicle => "other"
  | .other s => s

instance : ToString VehicleKind := ⟨VehicleKind.text⟩
instance : Coe String VehicleKind := ⟨VehicleKind.ofString⟩

/-- Text written for kinds (`kinds := ks` with a text list, a literal `kind := "car"`) is read by `ofString`, as an input
is: a misspelt kind is `other`, which no rule's kind meets. (The reverse bridge, a kind used as text, was removed on
2026-12-12 once every model compared constructors; a model that needs the text says `.text`.) -/
instance : Coe (List String) (List VehicleKind) := ⟨List.map VehicleKind.ofString⟩

/-- A declared kind (not `other` text). -/
def VehicleKind.declared : VehicleKind → Bool
  | .other _ => false | _ => true

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **The reader loses nothing**: the kind's text is the text read. -/
theorem VehicleKind.text_ofString (s : String) : (VehicleKind.ofString s).text = s := by
  unfold VehicleKind.ofString
  split <;> first | rfl | (subst_vars; rfl) | simp_all [VehicleKind.text]

/-- The `"assumedInputs"` note for the kind text `t` at `path`: `none` when it is a declared kind. -/
def VehicleKind.note (path t : String) : Option String :=
  if (VehicleKind.ofString t).declared then none
  else some s!"{path} \"{t}\" is not a declared vehicle kind: no rule by vehicle kind meets it"

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **An undeclared kind is always reported** (never matched silently: `declared = false` meets no kind a rule names). -/
theorem VehicleKind.note_reported (path t : String) (h : (VehicleKind.ofString t).declared = false) :
    (VehicleKind.note path t).isSome = true := by
  simp [VehicleKind.note, h]

-- provenance: regression (the reader on the declared names and on other text)
#guard ["car", "motorcycle", "truck", "bus", "van", "trailer", "tractor", "tricycle", "quadricycle", "scooter", "stationWagon", "semiTrailerTractor", "pickupSingleCab", "pickup", "caravan", "taxi", "rigidTruck", "minibus", "microbus", "deliveryVan", "coach", "moped", "machinery", "lorry", "forklift", "excavator", "bulldozer", "boat", "aircraft", "animalDrawn", "bicycle", "ambulance", "autoRickshaw", "autorickshaw", "ciclomotor", "coaster", "commercial", "crane", "earthmoving", "goodsVehicle", "heavyEquipment", "hearse", "humanHauler", "largeBus", "lightTruck", "locomotive", "lowSpeedCargo", "mediumBus", "motocicleta", "motoneta", "motorCycle", "motorTractor", "passenger", "passengerCar", "pickupVan", "primeMover", "privateMotorCar", "quadriciclo", "rail", "railVehicle", "smallMotorcycle", "snowmobile", "special", "specialOperation", "suv", "tankLorry", "trackedGoodsVehicle", "tram", "triciclo", "ute", "wheelSpecial", "other"].all (fun s => (VehicleKind.ofString s).declared && (VehicleKind.ofString s).text == s)
#guard VehicleKind.ofString "Car" == .other "Car" && VehicleKind.ofString "" == .other "" && !(VehicleKind.ofString "spaceship").declared
#guard (VehicleKind.note "assets[0].vehicleKind" "car").isNone && (VehicleKind.note "assets[0].vehicleKind" "Car").isSome

end TaxKernel.Global
