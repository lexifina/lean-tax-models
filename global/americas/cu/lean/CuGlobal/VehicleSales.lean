import CuGlobal.Pit
import TaxKernel.Global2.Vehicle

/-!
Cuba: occasional personal motor-vehicle sales. National rule, 2025 and 2026.
Ley113art42: "cuatro por ciento (4 %), sin deducción alguna";
art43: deed price if "igual o superior al valor referencial mínimo", otherwise that minimum;
art45: "ocho por ciento (8 %), a partir de la segunda transacción" in the same fiscal year.
Ley174art61 (2025) and Ley181art45 (2026) continue the tax; DL93art46.2 governs payment.
Input assessed is the event's applicable statutory minimum, not market value or historical cost.
Sources, exact quotations, hashes and limits: owners/CU/FIXES.md CU-13 and SOURCES.json.
-/
namespace CuGlobal.VehicleSales
open TaxKernel TaxKernel.Global AmerCommon Lean

def rawDisposal (g : CanonGlobal) (n : Nat) : Json :=
  ((arrField g.raw "disposals")[n]?).getD Json.null

/-- Empty amount records are neutral, including the count of sales. -/
def active (d : Disposal) (j : Json) : Bool :=
  d.proceeds != 0 || d.cost != 0 || d.costs != 0 || intField j "assessed" != 0

def vehicleCount (g : CanonGlobal) (person : Nat) : Nat :=
  (g.disposals.zipIdx.filter fun (d,n) =>
    d.kind == .vehicle && d.person == person && active d (rawDisposal g n)).length

/-- An event count must be a nonnegative integer; it is not a monetary amount. -/
def wholeCount (j : Json) (key : String) (fallback : Option Int) : Option Int :=
  match j.getObjVal? key with
  | .error _ => fallback
  | .ok (.num n) =>
      let scale : Int := (10 : Int) ^ n.exponent
      if n.mantissa >= 0 && n.mantissa % scale == 0 then some (n.mantissa / scale) else none
  | _ => none

def priorSales (g : CanonGlobal) (d : Disposal) (j : Json) : Option Int :=
  wholeCount j "cuPriorVehicleSales" (if vehicleCount g d.person <= 1 then some 0 else none)

def duplicateCount (g : CanonGlobal) (d : Disposal) (n : Nat) (prior : Int) : Bool :=
  g.disposals.zipIdx.any fun (other,i) =>
    i != n && other.kind == .vehicle && other.person == d.person &&
    active other (rawDisposal g i) && priorSales g other (rawDisposal g i) == some prior

def validDate (g : CanonGlobal) (j : Json) : Bool :=
  match j.getObjVal? "date" with
  | .error _ => true
  | .ok (.str s) => s.isEmpty || (match isoYmd? s with | some (y,_,_) => y == g.year | none => false)
  | _ => false

/-- Supplied sale counts must agree with any strictly ordered dates in the same payload. -/
def inconsistentOrder (g : CanonGlobal) (d : Disposal) (n : Nat) (prior : Int) : Bool :=
  match isoYmd? (strField (rawDisposal g n) "date") with
  | none => false
  | some (y,m,day) => g.disposals.zipIdx.any fun (other,i) =>
      let j := rawDisposal g i
      if i == n || other.kind != .vehicle || other.person != d.person || !active other j then false
      else match isoYmd? (strField j "date"), priorSales g other j with
        | some (oy,om,od), some op =>
            oy == y && ((dayOrd y m day < dayOrd oy om od && prior >= op) ||
              (dayOrd y m day > dayOrd oy om od && prior <= op))
        | _, _ => false

def ordinaryResident (g : CanonGlobal) (d : Disposal) (j : Json) : Bool :=
  let adult := ((arrField g.household.raw "adults")[d.person]?).getD Json.null
  [g.raw, g.household.raw, adult, j].all fun x =>
    !boolField x "nonResident" && ["", "permanentResident"].contains (strField x "cuSellerResidence")

def issue (g : CanonGlobal) (d : Disposal) (n : Nat) : Option String :=
  let j := rawDisposal g n
  if strField j "cuBuyerClass" "individual" != "individual" then
    some "buyer class outside ordinary natural-person motor-vehicle sales"
  else if strField j "cuSaleActivity" "occasional" != "occasional" then
    some "systematic or unclassified sale activity outside occasional personal income"
  else if !(["", "car", "motorcycle", "van", "truck", "bus", "tractor"].contains (strField j "vehicleKind")) then
    some "motor-vehicle class not established"
  else if !ordinaryResident g d j then
    some "seller residence outside ordinary resident personal-income scope"
  else if boolField j "foreign" || (!(strField j "sourceCountry").isEmpty && (strField j "sourceCountry").toUpper != "CU") || intField j "foreignTaxPaid" != 0 then
    some "foreign sale or foreign tax credit"
  else if (wholeCount j "person" (some 0)).isNone || d.person >= g.household.adults.length then
    some "seller person index invalid"
  else if d.proceeds < 0 || intField j "proceeds" (-1) < 0 || intField j "assessed" (-1) < 0 then
    some "nonnegative deed proceeds and statutory reference minimum (assessed) required"
  else if !validDate g j then
    some "sale date invalid or outside the rule year"
  else match priorSales g d j with
    | none => some "earlier vehicle-sale count absent for multiple sales, or not a nonnegative integer"
    | some prior => if duplicateCount g d n prior then
        some "duplicate earlier vehicle-sale counts for the same seller"
      else if inconsistentOrder g d n prior then
        some "earlier vehicle-sale counts contradict the supplied transaction dates"
      else none

def statute (g : CanonGlobal) : String :=
  "Ley113 arts19,41-45; DL93/2024 arts36(c),46.2; " ++
  (if g.year == 2026 then "Ley181 (2026) art45" else "Ley174 (2025) art61") ++
  "; occasional resident vehicle sale: higher deed/reference base, no cost deduction; first4%, later8% in same year"

def charges (g : CanonGlobal) : List Charge :=
  if g.entity != .household then [] else
  g.disposals.zipIdx.flatMap fun (d,n) =>
    let j := rawDisposal g n
    if d.kind != .vehicle || !active d j || (issue g d n).isSome then []
    else
      let rate := if priorSales g d j == some 0 then 400 else 800
      [charge .pit "Impuesto sobre Ingresos Personales (venta eventual de vehículo)" d.proceeds
        (fun p => max p (intField j "assessed")) (fun b => divR .down (rate * b) BP)
        (event := s!"disposal {n + 1}") (statute := statute g)]

def unsupportedDisposal (g : CanonGlobal) (d : Disposal) (n : Nat) : List String :=
  if !active d (rawDisposal g n) then [] else
  match issue g d n with
    | none => []
    | some why => [s!"1100 disposal {n + 1}: {why}; not computed"]

end CuGlobal.VehicleSales
