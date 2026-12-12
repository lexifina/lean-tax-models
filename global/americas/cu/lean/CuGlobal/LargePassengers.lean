import CuGlobal.Motorcycles
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Ley113arts154-160,183-186; DL21/2020Annex2/SpecialSecond; Ley174(2025)art89.
ClassA "Microbuses, ómnibus rígidos o articulados, camiones y otros similares":90/2250CUP.
Ley181(2026)art73/AnnexI independently450/11250CUP; passenger transport only.
Bothyear-specific laws: "cinco (5%) ... hasta el28de febrero". Sources/conditions:FIXES CU19.
-/
namespace CuGlobal.LargePassengers
open TaxKernel TaxKernel.Global AmerCommon Lean

def selected (v : Vehicle) (j : Json) : Bool :=
  Motorcycles.largePassengerBody v && !Motorcycles.specialUse j && !(Motorcycles.motorCargo v j)

def issue (g : CanonGlobal) (v : Vehicle) (j : Json) : Option String :=
  if TaxKernel.K.«foreign».bool j || (!(TaxKernel.K.«sourceCountry».str j).isEmpty && (TaxKernel.K.«sourceCountry».str j).toUpper != "CU") then
    some "vehicle situated outside the domestic scope"
  else if (Motorcycles.ownerGroup g j).isNone then some "statutory owner class not established for the entity"
  else if TaxKernel.K.«months».int j 12 != 12 || !Motorcycles.fullYear g v then
    some "partial possession, transfer or new registration; annual liability allocation not modelled"
  else if (Motorcycles.paymentFactor g j).isNone then some "payment date invalid or outside the rule year"
  else if Motorcycles.ownerGroup g j == some 0 then none
  else if !(["", "publicRoad"].contains (TaxKernel.K.«cuVehicleRoadClass».str j)) then
    some "non-public-road classification and equipment exemption not modelled"
  else if TaxKernel.K.«cuVehicleUse».str j != "passengersOnly" then
    some "passenger-use classification not established; cargo/mixed use not modelled in this class"
  else none

def fixedAmount (year : Nat) (group : Nat) : Int :=
  if group == 0 then 0
  else if year == 2026 then (if group == 1 then 450 else 11250)
  else if group == 1 then 90 else 2250

def statute (g : CanonGlobal) : String :=
  "Ley113 arts154-160,183-186; DL21/2020 SpecialSecond/Annex2; " ++
  (if g.year == 2026 then "Ley181 (2026) art73/AnnexI" else "Ley174 (2025) art89") ++
  "; full-year ClassA minibus/bus/passenger truck; art185 exempt owners; annual5% payment-through-Feb28 benefit"

def charges (g : CanonGlobal) : List Charge :=
  (g.vehicles.zip (Motorcycles.rawVehicles g)).flatMap fun (v,j) =>
    if !(selected v j) || (issue g v j).isSome then []
    else
      let amount := fixedAmount g.year ((Motorcycles.ownerGroup g j).getD 0)
      let factor := (Motorcycles.paymentFactor g j).getD 10000
      [charge .useOfGoods "Impuesto sobre el Transporte Terrestre (ómnibus y camiones de pasajeros)" amount id
        (fun b => divR .down (b * factor) BP) (event := v.source) (statute := statute g)]

def unsupported (g : CanonGlobal) : List String :=
  (g.vehicles.zip (Motorcycles.rawVehicles g)).flatMap fun (v,j) =>
    if !(selected v j) then [] else
    match issue g v j with
      | none => []
      | some why => [s!"5200 {v.source}: {why}; not computed"]

def family : Family :=
  { name := "5200 transporte terrestre (ómnibus y camiones de pasajeros)", covers := [.useOfGoods], run := fun _ g _ => charges g }

end CuGlobal.LargePassengers
