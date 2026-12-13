import CuGlobal.Pit
import TaxKernel.Global2.Vehicle
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Cuba passenger motorcycles, full-year possession. Ley113 arts154-157,183-186;
DecreeLaw21/2020 SpecialSecond/Annex2; 2025 Ley174art89; 2026 Ley181art73/AnnexI.
"Motocicletas ... transporte de personas exclusivamente": 2025 CUP22/550;
2026 CUP110/2750. "carro lateral o cama adjunta": 2025 CUP30/750;
2026 CUP150/3750. Annual budgets each: "cinco (5 %) ... hasta el 28 de febrero".
Legal owner/use classifications and all scope limits: owners/CU/FIXES.md CU-07.
-/
namespace CuGlobal.Motorcycles
open TaxKernel TaxKernel.Global AmerCommon Lean

def rawVehicles (g : CanonGlobal) : List Json :=
  (g.assets.zipIdx.filter fun (a, _) => a.kind == .vehicle).map (fun (_, i) => assetJson g i)
  ++ (if g.entity == .company then
    let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null
    (TaxKernel.K.«vehicles».arr cj).toList
    else [])

/-- 0 is a specifically cited exempt vehicle/owner class; 1/2 are the statutory columns. -/
def ownerGroup (g : CanonGlobal) (j : Json) : Option Nat :=
  let c := TaxKernel.K.«cuVehicleOwnerClass».str j
  if c == "accreditedDiplomaticVehicle" then some 0
  else if g.entity == .household then
    if c == "permanentResident" then some 1
    else if c == "nonPermanentResident" then some 2 else none
  else if ["defenceBudgetUnit", "interiorBudgetUnit"].contains c then some 0
  else if ["cubanStateEntity", "whollyCubanCompany", "foreignInvestmentEntity", "marielEntity", "cooperative", "association"].contains c then some 1
  else if ["foreignBranch", "foreignAgent", "foreignRepresentation"].contains c then some 2
  else none

def fullYear (g : CanonGlobal) (v : Vehicle) : Bool :=
  v.months == 12 && !v.newReg && (v.firstRegYear == 0 || v.firstRegYear < g.year) &&
  (v.heldFrom == .absent || (match v.heldFrom.ymd? with
    | some (y,m,d) => dayOrd y m d <= dayOrd g.year 1 1 | none => false)) &&
  (v.heldTo == .absent || (match v.heldTo.ymd? with
    | some (y,m,d) => dayOrd y m d >= dayOrd g.year 12 31 | none => false))

def paymentFactor (g : CanonGlobal) (j : Json) : Option Int :=
  let s := TaxKernel.K.«cuVehiclePaymentDate».str j
  if s.isEmpty then some 10000
  else match isoYmd? s with
    | some (y,m,d) => if y != g.year then none
        else some (if dayOrd y m d <= dayOrd y 2 28 then 9500 else 10000)
    | none => none

def issue (g : CanonGlobal) (v : Vehicle) (j : Json) : Option String :=
  if v.kind != .motorcycle then some "vehicle kind outside passenger motorcycles"
  else if TaxKernel.K.«foreign».bool j || (!(TaxKernel.K.«sourceCountry».str j).isEmpty && (TaxKernel.K.«sourceCountry».str j).toUpper != "CU") then
    some "vehicle situated outside the domestic scope; not modelled"
  else if TaxKernel.K.«cuVehicleUse».str j != "passengersOnly" then some "exclusive passenger-use classification not established"
  else if (ownerGroup g j).isNone then some "statutory owner class not established for the entity"
  else if TaxKernel.K.«months».int j 12 != 12 || !fullYear g v then some "partial possession, transfer or new registration; annual liability allocation not modelled"
  else if (paymentFactor g j).isNone then some "payment date invalid or outside the rule year"
  else none

def fixedAmount (year : Nat) (group : Nat) (sidecar : Bool) : Int :=
  if group == 0 then 0
  else if year == 2026 then
    if sidecar then (if group == 1 then 150 else 3750)
    else (if group == 1 then 110 else 2750)
  else if sidecar then (if group == 1 then 30 else 750)
    else (if group == 1 then 22 else 550)

def statute (g : CanonGlobal) : String :=
  "Ley113 arts154-157,183-186; DecreeLaw21 SpecialSecond/Annex2; " ++
  (if g.year == 2026 then "Ley181 (2026) art73/AnnexI" else "Ley174 (2025) art89") ++
  "; passenger-only full-year motorcycle; art185 exempt classes; annual 5% early-payment benefit"

def charges (g : CanonGlobal) : List Charge :=
  (g.vehicles.zip (rawVehicles g)).flatMap fun (v,j) =>
    if (issue g v j).isSome then []
    else
      let amount := fixedAmount g.year ((ownerGroup g j).getD 0) (TaxKernel.K.«cuHasSidecar».bool j)
      let factor := (paymentFactor g j).getD 10000
      [charge .useOfGoods "Impuesto sobre el Transporte Terrestre (motocicletas)" amount id
        (fun b => divR .down (b * factor) BP) (event := v.source) (statute := statute g)]

/-- Actual ClassC uses whose tariff/status is computed by SpecialVehicles. -/
def specialUse (j : Json) : Bool :=
  ["humanitarian", "ambulance", "funeral"].contains (TaxKernel.K.«cuVehicleUse».str j)

def largePassengerBody (v : Vehicle) : Bool :=
  ([.bus, .minibus, .microbus, .truck] : List TaxKernel.Global.VehicleKind).contains v.kind

def motorCargo (v : Vehicle) (j : Json) : Bool :=
  ([.truck, .motorcycle, .scooter] : List TaxKernel.Global.VehicleKind).contains v.kind && TaxKernel.K.«cuVehicleUse».str j == "cargo"

def unsupported (g : CanonGlobal) : List String :=
  (g.vehicles.zip (rawVehicles g)).flatMap fun (v,j) =>
    if specialUse j || v.kind == .animalDrawn || largePassengerBody v || motorCargo v j then [] else
    match issue g v j with
    | none => []
    | some why => [s!"5200 {v.source}: {why}; not computed"]

def family : Family :=
  { name := "5200 transporte terrestre (motocicletas de pasajeros)", covers := [.useOfGoods],
    run := fun _ g _ => charges g }

end CuGlobal.Motorcycles
