import CuGlobal.Motorcycles
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Cuba ClassC special-service land vehicles, full-year domestic possession.
2025 DL21/2020Annex2: "Humanitarios ... asilos e instituciones humanitarias ... fines benéficos"
CUP6/150; "Ambulancias"45/1125; "Funerarios ... funerarias y otros servicios auxiliares"54/1350.
2026 Ley181art73/AnnexI independently prints "Exento" in both columns for all three rows.
Both annual budgets: "cinco (5%) ... hasta el28de febrero"; no monthly proration inferred.
Owner/use/period scope and source versions/hashes: owners/CU/FIXES.md CU-17; SOURCES.json.
-/
namespace CuGlobal.SpecialVehicles
open TaxKernel TaxKernel.Global AmerCommon Lean

def issue (g : CanonGlobal) (v : Vehicle) (j : Json) : Option String :=
  if !(([.car, .van, .bus, .truck, .motorcycle, .ambulance, .hearse] : List TaxKernel.Global.VehicleKind).contains v.kind) then
    some "terrestrial motor-vehicle body class not established"
  else if TaxKernel.K.«foreign».bool j || (!(TaxKernel.K.«sourceCountry».str j).isEmpty && (TaxKernel.K.«sourceCountry».str j).toUpper != "CU") then
    some "vehicle situated outside the domestic scope"
  else if (Motorcycles.ownerGroup g j).isNone then some "statutory owner class not established for the entity"
  else if TaxKernel.K.«months».int j 12 != 12 || !Motorcycles.fullYear g v then
    some "partial possession, transfer or new registration; annual liability allocation not modelled"
  else if (Motorcycles.paymentFactor g j).isNone then some "payment date invalid or outside the rule year"
  else if Motorcycles.ownerGroup g j == some 0 then none
  else if TaxKernel.K.«cuVehicleUse».str j == "humanitarian" &&
      !(["careHome", "humanitarianInstitution"].contains (TaxKernel.K.«cuVehicleOperator».str j)) then
    some "care-home or humanitarian-institution operator for charitable vehicle use not established"
  else if TaxKernel.K.«cuVehicleUse».str j == "funeral" &&
      !(["funeralHome", "auxiliaryFuneralService"].contains (TaxKernel.K.«cuVehicleOperator».str j)) then
    some "funeral-home or auxiliary-funeral-service operator not established"
  else none

def fixedAmount (year : Nat) (group : Nat) (use : String) : Int :=
  if group == 0 || year == 2026 then 0
  else if use == "humanitarian" then (if group == 1 then 6 else 150)
  else if use == "ambulance" then (if group == 1 then 45 else 1125)
  else if use == "funeral" then (if group == 1 then 54 else 1350)
  else 0

def statute (g : CanonGlobal) : String :=
  "Ley113 arts154-160,183-186; DL21/2020 SpecialSecond/Annex2; " ++
  (if g.year == 2026 then "Ley181 (2026) art73/AnnexI: ClassC humanitarian/ambulance/funeral vehicles exempt"
   else "Ley174 (2025) art89: ClassC humanitarian6/150, ambulance45/1125, funeral54/1350 CUP by owner group") ++
  "; full-year statutory special use; art185 exempt owners; annual5% payment-through-Feb28 benefit"

def charges (g : CanonGlobal) : List Charge :=
  (g.vehicles.zip (Motorcycles.rawVehicles g)).flatMap fun (v,j) =>
    if !Motorcycles.specialUse j || (issue g v j).isSome then []
    else
      let amount := fixedAmount g.year ((Motorcycles.ownerGroup g j).getD 0) (TaxKernel.K.«cuVehicleUse».str j)
      let factor := (Motorcycles.paymentFactor g j).getD 10000
      [charge .useOfGoods "Impuesto sobre el Transporte Terrestre (servicios especiales)" amount id
        (fun b => divR .down (b * factor) BP) (event := v.source) (statute := statute g)]

def unsupported (g : CanonGlobal) : List String :=
  (g.vehicles.zip (Motorcycles.rawVehicles g)).flatMap fun (v,j) =>
    if !Motorcycles.specialUse j || v.kind == .animalDrawn then [] else
    match issue g v j with
      | none => []
      | some why => [s!"5200 {v.source}: {why}; not computed"]

def family : Family :=
  { name := "5200 transporte terrestre (servicios especiales)", covers := [.useOfGoods], run := fun _ g _ => charges g }

end CuGlobal.SpecialVehicles
