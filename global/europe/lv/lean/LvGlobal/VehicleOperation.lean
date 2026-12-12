import LvGlobal.F2Vehicles9
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace LvGlobal.VehicleOperation
open TaxKernel TaxKernel.Global

def taxName : String := "Transportlīdzekļa ekspluatācijas nodoklis"

def electricExemption : VehicleTax :=
  { name := taxName, kinds := ["car", "motorcycle", "tricycle", "quadricycle", "bus", "truck"], fuels := [.electric],
    statute := "Transportlīdzekļa ekspluatācijas nodokļa un uzņēmumu vieglo transportlīdzekļu nodokļa likums, 6. panta pirmās daļas 15. punkts" }

def electricYears (year : Nat) : Bool := year == 2025 || year == 2026

def electricVehicle (vehicle : Vehicle) : Bool :=
  vehicle.fuel == .electric && electricExemption.kinds.contains vehicle.kind

private def busTariff : VehicleTax :=
  { name := taxName, kinds := ["bus"], «when» := [(.massKg, 0, 3500)],
    parts := [(.massKg, { bands := [(0, 21), (1501, 39), (1801, 72), (2101, 87), (2601, 114)] })],
    statute := "Transportlīdzekļa ekspluatācijas nodokļa un uzņēmumu vieglo transportlīdzekļu nodokļa likums, 4. panta desmitās daļas 1.–5. punkts" }

private def emissionTariff (kind : String) (minMass maxMass : Int) (bands : List (Int × Int))
    (article : String) : VehicleTax :=
  { name := taxName, kinds := [kind], «when» := [(.massKg, minMass, maxMass)],
    parts := [(.euroClass, { bands })],
    statute := "Transportlīdzekļa ekspluatācijas nodokļa un uzņēmumu vieglo transportlīdzekļu nodokļa likums, " ++ article }

private def commercialVehicleTariffs : List VehicleTax :=
  [busTariff,
   emissionTariff "bus" 3500 12000 [(0, 279), (3, 198), (5, 132), (6, 105)] "4. panta desmitās daļas 6. punkts",
   emissionTariff "bus" 12000 VehicleTax.noBound [(0, 330), (3, 231), (5, 171), (6, 132)] "4. panta desmitās daļas 7. punkts",
   emissionTariff "truck" 3500 12000 [(0, 477), (3, 330), (5, 213), (6, 159)] "4. panta vienpadsmitā daļa"]

def schedules (year : Nat) : List VehicleTax :=
  let base := if year == 2026 then F2Vehicles9.taxes26 else F2Vehicles9.taxes25
  if electricYears year then base ++ commercialVehicleTariffs else base.filter (fun tariff => tariff.kinds != ["truck"])

private def truncateMeasure (record : Lean.Json) (key : String) : Lean.Json :=
  match record.getObjVal? key with
  | .ok (.num value) =>
    if value.exponent == 0 || decide (value.mantissa < 0) then record
    else record.setObjVal! key (Lean.toJson (value.mantissa / (10 : Int) ^ value.exponent))
  | _ => record

private def truncateVehicleArray (record : Lean.Json) (key : String) : Lean.Json :=
  match record.getObjVal? key with
  | .ok (.arr vehicles) => record.setObjVal! key (.arr (vehicles.map fun vehicle =>
      if VehicleFuel.ofString (TaxKernel.K.«fuel».str vehicle) == .electric then vehicle else
        ["co2GKm", "massKg", "engineCcm", "engineCc", "engineKw"].foldl truncateMeasure vehicle))
  | _ => record

private def rateInputs (g : CanonGlobal) : CanonGlobal :=
  if !(electricYears g.year) then g else
  let raw := truncateVehicleArray g.raw "assets"
  let raw := match raw.getObjVal? TaxKernel.K.«company».name with
    | .ok (company@(.obj _)) => raw.setObjVal! TaxKernel.K.«company».name (truncateVehicleArray company "vehicles")
    | _ => raw
  { g with raw }

def charges (g : CanonGlobal) : List Charge :=
  let g := rateInputs g
  let taxes := schedules g.year
  if !(electricYears g.year) then vehicleTaxCharges taxes g else
    g.vehicles.zipIdx.flatMap fun (vehicle, index) =>
      if electricVehicle vehicle then
        if vehicle.engineCcm > 0 then [] else [electricExemption.toChargeIn g vehicle index]
      else
        (taxes.filter (·.computesIn g vehicle)).map (·.toChargeIn g vehicle index)

def notes (g : CanonGlobal) : List String :=
  let g := rateInputs g
  let taxes := schedules g.year
  if !(electricYears g.year) then
    vehicleTaxUnknown taxName taxes g ++ vehicleTaxUnmatched taxName taxes g
  else
    let withExemption := taxes ++ [electricExemption]
    vehicleTaxUnknown taxName withExemption g ++ vehicleTaxUnmatched taxName withExemption g ++
      (g.vehicles.zipIdx.filterMap fun (vehicle, index) =>
        if electricVehicle vehicle && decide (0 < vehicle.engineCcm) then
          some s!"5200 {taxName}: vehicle {index + 1} ({vehicle.source}, {vehicle.kind}): electric fuel and positive combustion-engine displacement conflict (grade C)"
        else none)

def family : Family := { F2Vehicles9.family25 with run := fun _ g _ => charges g }

end LvGlobal.VehicleOperation
