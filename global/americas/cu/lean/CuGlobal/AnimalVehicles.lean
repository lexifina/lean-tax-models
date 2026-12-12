import CuGlobal.Motorcycles
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Animal-drawn land vehicles: Ley113 arts154-160,183-186; DL21/2020Annex2/SpecialSecond.
2025 continuedLey174art89;2026 separatelyreplacedLey181art73/AnnexI.
"uso exclusivo ... propietarios"22/550 then110/2750; "servicios públicos"30/750 then150/3750.
Cargo "capacidad máxima de carga":2wheels up to1t18/450, to2t22/550, above30/750 in2025;
2026 independently90/2250,110/2750,150/3750.4wheels up to2t22/550,to4t30/750,above45/1125;
2026 independently110/2750,150/3750,225/5625. Originalrows,conditions,URLs/hashes:FIXES CU18.
-/
namespace CuGlobal.AnimalVehicles
open TaxKernel TaxKernel.Global AmerCommon Lean

/-- Exact positive decimal represented as mantissa and positive scale, not rounded mass. -/
def positiveNumber (j : Json) (key : String) : Option (Int × Int) :=
  match j.getObjVal? key with
  | .ok (.num n) => if n.mantissa > 0 then some (n.mantissa, (10 : Int) ^ n.exponent) else none
  | _ => none

def cargoBand (j : Json) : Option Nat :=
  match positiveNumber j "cuWheels", positiveNumber j "cuLoadCapacityKg" with
  | some (w, ws), some (m, ms) =>
      if w == 2 * ws then some (if m <= 1000 * ms then 2 else if m <= 2000 * ms then 3 else 4)
      else if w == 4 * ws then some (if m <= 2000 * ms then 5 else if m <= 4000 * ms then 6 else 7)
      else none
  | _, _ => none

def band (j : Json) : Option Nat :=
  match TaxKernel.K.«cuVehicleUse».str j with
  | "privatePassenger" => some 0
  | "publicPassenger" => some 1
  | "cargo" => cargoBand j
  | _ => none

def issue (g : CanonGlobal) (v : Vehicle) (j : Json) : Option String :=
  if TaxKernel.K.«foreign».bool j || (!(TaxKernel.K.«sourceCountry».str j).isEmpty && (TaxKernel.K.«sourceCountry».str j).toUpper != "CU") then
    some "vehicle situated outside the domestic scope"
  else if TaxKernel.K.«cuVehicleOwnerClass».str j == "accreditedDiplomaticVehicle" then
    some "diplomatic motor-vehicle exemption does not establish animal-vehicle owner class"
  else if (Motorcycles.ownerGroup g j).isNone then some "statutory owner class not established for the entity"
  else if TaxKernel.K.«months».int j 12 != 12 || !Motorcycles.fullYear g v then
    some "partial possession, transfer or new registration; annual liability allocation not modelled"
  else if (Motorcycles.paymentFactor g j).isNone then some "payment date invalid or outside the rule year"
  else if Motorcycles.ownerGroup g j == some 0 then none
  else if !(["", "publicRoad"].contains (TaxKernel.K.«cuVehicleRoadClass».str j)) then
    some "non-public-road classification and equipment exemption not modelled"
  else if (band j).isNone then
    some "animal-vehicle use or cargo wheel count/maximum load capacity not established"
  else none

def fixedAmount (year : Nat) (group : Nat) (b : Nat) : Int :=
  if group == 0 then 0
  else
    let rates : List (Int × Int) := if year == 2026 then
      [(110,2750),(150,3750),(90,2250),(110,2750),(150,3750),(110,2750),(150,3750),(225,5625)]
    else [(22,550),(30,750),(18,450),(22,550),(30,750),(22,550),(30,750),(45,1125)]
    let pair := (rates[b]?).getD (0,0)
    if group == 1 then pair.1 else pair.2

def statute (g : CanonGlobal) : String :=
  "Ley113 arts154-160,183-186; DL21/2020 SpecialSecond/Annex2; " ++
  (if g.year == 2026 then "Ley181 (2026) art73/AnnexI" else "Ley174 (2025) art89") ++
  "; animal-drawn full-year vehicle: actual passenger use or cargo wheels/maximum capacity; art185(b) budget units; annual5% payment-through-Feb28 benefit"

def charges (g : CanonGlobal) : List Charge :=
  (g.vehicles.zip (Motorcycles.rawVehicles g)).flatMap fun (v,j) =>
    if v.kind != "animalDrawn" || (issue g v j).isSome then []
    else
      let amount := fixedAmount g.year ((Motorcycles.ownerGroup g j).getD 0) ((band j).getD 0)
      let factor := (Motorcycles.paymentFactor g j).getD 10000
      [charge .useOfGoods "Impuesto sobre el Transporte Terrestre (tracción animal)" amount id
        (fun b => divR .down (b * factor) BP) (event := v.source) (statute := statute g)]

def unsupported (g : CanonGlobal) : List String :=
  (g.vehicles.zip (Motorcycles.rawVehicles g)).flatMap fun (v,j) =>
    if v.kind != "animalDrawn" then [] else
    match issue g v j with
      | none => []
      | some why => [s!"5200 {v.source}: {why}; not computed"]

def family : Family :=
  { name := "5200 transporte terrestre (tracción animal)", covers := [.useOfGoods], run := fun _ g _ => charges g }

end CuGlobal.AnimalVehicles
