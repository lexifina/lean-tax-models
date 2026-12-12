import CuGlobal.AnimalVehicles
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Class B lower motor-cargo brackets: DL21/2020Annex2 continued by Ley174(2025)art89;
Ley181(2026)art73/AnnexI independently replaces amounts.
"peso bruto no exceda de una tonelada"30/750CUP then150/3750;
"más de una y hasta dos toneladas"75/1875 then375/9375;
"más de dos y hasta cinco toneladas"90/2250 then450/11250.
"gomas neumáticas"; "peso bruto ... inspección técnica actualizada".
Full conditions, original words, officialURLs/version/hashes: owners/CU/FIXES.md CU20.
-/
namespace CuGlobal.MotorCargo
open TaxKernel TaxKernel.Global AmerCommon Lean

def band (v : Vehicle) (j : Json) : Option Nat :=
  match AnimalVehicles.positiveNumber j "cuCurrentInspectionGrossKg" with
  | none => none
  | some (m,s) =>
      if m <= 1000 * s then some 0
      else if v.kind != "truck" then none
      else if m <= 2000 * s then some 1
      else if m <= 5000 * s then some 2
      else none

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
  else if TaxKernel.K.«cuTyreClass».str j != "pneumatic" then some "pneumatic-tyre classification not established"
  else if (AnimalVehicles.positiveNumber j "cuCurrentInspectionGrossKg").isNone then
    some "current technical-inspection gross weight not established"
  else if (band v j).isNone then
    some "weight outside implemented truck up-to-5t or motorcycle/scooter up-to-1t tariff; remaining ClassB tariff not modelled"
  else none

def fixedAmount (year : Nat) (group : Nat) (b : Nat) : Int :=
  if group == 0 then 0
  else
    let rates : List (Int × Int) := if year == 2026 then [(150,3750),(375,9375),(450,11250)]
      else [(30,750),(75,1875),(90,2250)]
    let pair := (rates[b]?).getD (0,0)
    if group == 1 then pair.1 else pair.2

def statute (g : CanonGlobal) : String :=
  "Ley113 arts154-160,183-186; DL21/2020 SpecialSecond/Annex2; " ++
  (if g.year == 2026 then "Ley181 (2026) art73/AnnexI" else "Ley174 (2025) art89") ++
  "; full-year ClassB pneumatic-tyre cargo vehicle; current inspected gross weight; lower fixed brackets; art185 exempt owners; annual5% payment-through-Feb28 benefit"

def charges (g : CanonGlobal) : List Charge :=
  (g.vehicles.zip (Motorcycles.rawVehicles g)).flatMap fun (v,j) =>
    if !(Motorcycles.motorCargo v j) || (issue g v j).isSome then []
    else
      let amount := fixedAmount g.year ((Motorcycles.ownerGroup g j).getD 0) ((band v j).getD 0)
      let factor := (Motorcycles.paymentFactor g j).getD 10000
      [charge .useOfGoods "Impuesto sobre el Transporte Terrestre (carga motorizada)" amount id
        (fun b => divR .down (b * factor) BP) (event := v.source) (statute := statute g)]

def unsupported (g : CanonGlobal) : List String :=
  (g.vehicles.zip (Motorcycles.rawVehicles g)).flatMap fun (v,j) =>
    if !(Motorcycles.motorCargo v j) then [] else
    match issue g v j with
      | none => []
      | some why => [s!"5200 {v.source}: {why}; not computed"]

def family : Family :=
  { name := "5200 transporte terrestre (carga motorizada)", covers := [.useOfGoods], run := fun _ g _ => charges g }

end CuGlobal.MotorCargo
