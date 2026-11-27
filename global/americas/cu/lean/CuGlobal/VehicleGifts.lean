import CuGlobal.HomeGifts

/-!
Cuba: whole registered motor-vehicle gifts between natural persons.
Ley113 arts196,198-199,204-206; 2025 Ley174art90.1-3; 2026 Ley181art74.1-3.
Art204: deed value if "igual o superior al valor referencial mínimo", otherwise the minimum.
Art205(a): "cuatro por ciento (4 %)"; each annual art90.3/art74.3:
"dos por ciento (2 %) ... entre cónyuges y familiares hasta el quinto grado de consanguinidad".
Actual cuDeedValue and assessed (reference minimum) are supplied in CUP, not inferred from market value.
cuConsanguinityDegree is the blood-relationship degree for the exceptional family rate.
The interaction of that benefit with prior vehicle ownership is not computed.
Sources/conditions: CU-09; SOURCES.json. National Cuba.
-/
namespace CuGlobal.VehicleGifts
open TaxKernel TaxKernel.Global AmerCommon Lean

def isVehicle (j : Json) : Bool := strField j "assetKind" == "vehicle"

def relationRate (t : Transfer) (j : Json) : Option Int :=
  let d := intField j "cuConsanguinityDegree" (-1)
  match t.relation with
  | .spouse => if d == -1 || d == 0 then some 200 else none
  | .unrelated => if d == -1 || d == 0 then some 400 else none
  | .child | .parent => if d == 1 then some 200 else none
  | .grandchild | .sibling => if d == 2 then some 200 else none
  | .nieceNephew => if d == 3 then some 200 else none
  | .otherRelative => if d >= 1 then some (if d <= 5 then 200 else 400) else none
  | .charity => none

def issue (g : CanonGlobal) (t : Transfer) (x : TransferX) (j : Json) : Option String :=
  if g.entity != .household || strField j "cuDonorClass" "individual" != "individual" then
    some "party class outside ordinary natural-person motor-vehicle gifts"
  else if !(["", "car", "motorcycle", "van", "truck", "bus", "tractor"].contains (strField j "vehicleKind")) then
    some "motor-vehicle class not established"
  else if !(["", "spouse", "child", "grandchild", "parent", "sibling", "nieceNephew", "otherRelative", "unrelated"].contains (strField j "relation")) then
    some "relationship class not established"
  else if (relationRate t j).isNone then
    some "blood-relationship degree absent or inconsistent with relationship; family rate not established"
  else if boolField j "foreign" || (!(strField j "sourceCountry").isEmpty && (strField j "sourceCountry").toUpper != "CU") || intField j "foreignTaxPaid" != 0 then
    some "foreign property or foreign tax credit"
  else if intField j "cuDeedValue" (-1) < 0 || t.assessed < 0 then
    some "declared deed value (cuDeedValue) or statutory reference minimum (assessed) absent"
  else if intField j "cuVehiclesAlreadyOwned" < 0 then
    some "negative previously owned vehicle count"
  else if relationRate t j == some 200 && intField j "cuVehiclesAlreadyOwned" > 0 then
    some "family-rate benefit with prior motor-vehicle ownership; interaction with Ley113art206 unresolved"
  else if x.realPropertyValue > 0 || t.homeValue > 0 || t.businessValue > 0 then
    some "mixed or partial property components outside a whole motor-vehicle gift"
  else none

def statute (g : CanonGlobal) : String :=
  "Ley113 arts196,198-199,204-206; " ++
    (if g.year == 2026 then "Ley181 (2026) art74.1-3" else "Ley174 (2025) art90.1-3") ++
    "; higher of declared deed value and reference minimum; ordinary4%, spouse/blood-family through degree5:2%"

def charges (g : CanonGlobal) : List Charge :=
  (transfersX g).zipIdx.flatMap fun ((t, x), i) =>
    let j := HomeGifts.rawTransfer g i
    if t.kind != .gift || !isVehicle j || (issue g t x j).isSome then []
    else
      let rate := (relationRate t j).getD 0
      let effectiveRate := if rate == 400 then rate * (1 + pos (intField j "cuVehiclesAlreadyOwned")) else rate
      let declared := intField j "cuDeedValue"
      [charge .estate "Impuesto sobre Transmisión de Bienes (donación de vehículo)" declared
        (fun _ => max declared t.assessed) (fun b => divR .down (effectiveRate * pos b) BP)
        (event := s!"gift {i + 1}") (statute := statute g)]

def unsupported (g : CanonGlobal) : List String :=
  if g.entity == .company then
    (arrField g.raw "transfers").toList.zipIdx.flatMap fun (j, i) =>
      if strField j "kind" != "gift" || !isVehicle j then []
      else [s!"4300 gift {i + 1}: recipient class outside ordinary natural-person motor-vehicle gifts; not computed"]
  else (transfersX g).zipIdx.flatMap fun ((t, x), i) =>
    let j := HomeGifts.rawTransfer g i
    if t.kind != .gift || !isVehicle j then []
    else match issue g t x j with
      | none => []
      | some why => [s!"4300 gift {i + 1}: {why}; not computed"]

end CuGlobal.VehicleGifts
