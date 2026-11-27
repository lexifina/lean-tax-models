import CuGlobal.Pit
import TaxKernel.Global2.Vehicle

/-!
Cuba: registered inland vessels, full-year possession, national rules.
Ley113 arts154-157,189-193 in official 2021 and January2026 consolidations;
2025 Ley174art61(h)/FinalSixth; 2026 Ley181arts45(h),73.1/3.
Art193: mechanical recreation "ochenta pesos (80.00)"; commercial fishing
"treinta pesos (30.00)"; research "quince pesos (15.00)"; passengers
"cuarenta pesos (40.00)"; forestry/beekeeping/other commercial "veinticinco
pesos (25.00)"; rowing/sailing recreation "sesenta pesos (60.00)" and
commercial fishing "veinte pesos (20.00)". Fixed principal-act tariffs,
separately checked for both rule years; no land-vehicle multiplier.
2026 Ley181art73.3: "cinco (5 %) ... hasta el 28 de febrero" includes vessels.
2025 Ley174FinalSixth repeals art158; art89.2 covers land transport only.
Sources, conditions and limits
-/
namespace CuGlobal.InlandVessels
open TaxKernel TaxKernel.Global AmerCommon Lean

def lines (g : CanonGlobal) : List (Nat × Json) :=
  ((arrField g.raw "assets").toList.zipIdx.filter fun (j, _) =>
    strField j "kind" == "vessel").map fun (j,i) => (i,j)

def tariff (j : Json) : Option Int :=
  let propulsion := strField j "cuVesselPropulsion"
  let use := strField j "cuVesselRegisteredUse"
  if propulsion == "mechanical" then
    if use == "sportFishingOrRecreation" then some 80
    else if use == "commercialOrSelfSupplyFishing" then some 30
    else if use == "research" then some 15
    else if use == "passengers" then some 40
    else if use == "forestryBeekeepingOrOtherCommercial" then some 25
    else none
  else if propulsion == "rowing" || propulsion == "sailing" then
    if use == "sportFishingOrRecreation" then some 60
    else if use == "commercialFishing" then some 20
    else none
  else none

/-- Article191 names budgetary and enterprise sectors, plus actual defence/internal-order use. -/
def ministryIssue (g : CanonGlobal) (j : Json) : Option String :=
  let ministry := strField j "cuVesselOwnerMinistry"
  if ministry.isEmpty || ministry == "other" then none
  else if !(["armedForces", "interior"].contains ministry) then some "owner ministry classification not supported"
  else if g.entity != .company then some "ministry ownership inconsistent with household entity"
  else if !(["budgetary", "enterprise"].contains (strField j "cuVesselOwnerSector")) then some "ministry owner sector not established"
  else if !(["defence", "internalOrder", "other"].contains (strField j "cuVesselPublicUse")) then some "defence or internal-order linkage not established"
  else none

def exempt (j : Json) : Bool :=
  ["armedForces", "interior"].contains (strField j "cuVesselOwnerMinistry") &&
  ["budgetary", "enterprise"].contains (strField j "cuVesselOwnerSector") &&
  ["defence", "internalOrder"].contains (strField j "cuVesselPublicUse")

/-- A supplied possession boundary or new registration must be resolved before charging a whole year. -/
def fullYear (g : CanonGlobal) (j : Json) : Bool :=
  intField j "months" 12 == 12 && !boolField j "newReg" &&
  !boolField j "cuVesselPriorOwnerPaid" &&
  (intField j "firstRegYear" == 0 || (intField j "firstRegYear" > 0 && intField j "firstRegYear" < Int.ofNat g.year)) &&
  ((strField j "heldFrom").isEmpty || (match isoYmd? (strField j "heldFrom") with
    | some (y,m,d) => dayOrd y m d <= dayOrd g.year 1 1 | none => false)) &&
  ((strField j "heldTo").isEmpty || (match isoYmd? (strField j "heldTo") with
    | some (y,m,d) => dayOrd y m d >= dayOrd g.year 12 31 | none => false))

def paymentFactor (g : CanonGlobal) (j : Json) : Option Int :=
  let s := strField j "cuVesselPaymentDate"
  if s.isEmpty then some 10000
  else match isoYmd? s with
    | some (y,m,d) => if y != g.year then none else
      some (if g.year == 2026 && dayOrd y m d <= dayOrd y 2 28 then 9500 else 10000)
    | none => none

def optionalStringValid (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok (.str _) => true
  | _ => false

def optionalBoolValid (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok (.bool _) => true
  | _ => false

def optionalIntValid (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok v => v.getInt?.isOk

def issue (g : CanonGlobal) (j : Json) : Option String :=
  if !(["foreign", "newReg", "cuVesselPriorOwnerPaid"].all (optionalBoolValid j)) ||
      !(["months", "firstRegYear"].all (optionalIntValid j)) ||
      !(["sourceCountry", "heldFrom", "heldTo", "cuVesselPaymentDate", "cuVesselOwnerMinistry",
         "cuVesselOwnerSector", "cuVesselPublicUse", "cuVesselMaritimeList"].all (optionalStringValid j)) then
    some "vessel factual field has an invalid JSON type"
  else if strField j "cuVesselRegistrationCountry" != "CU" then some "Cuban vessel registration not established"
  else if boolField j "foreign" || (!(strField j "sourceCountry").isEmpty && (strField j "sourceCountry").toUpper != "CU") then
    some "foreign situs outside the inland domestic scope"
  else if strField j "cuVesselRegistrationGroup" != "inland" then some "registered vessel group outside inland rivers/dams/reservoirs"
  else if !(strField j "cuVesselMaritimeList").isEmpty then some "maritime registry list inconsistent with inland group"
  else if (ministryIssue g j).isSome then ministryIssue g j
  else if !fullYear g j then some "partial possession, transfer, prior-owner payment or new registration not modelled"
  else if (paymentFactor g j).isNone then some "payment date invalid or outside the rule year"
  else if !exempt j && (tariff j).isNone then some "registered inland propulsion/use combination not established"
  else none

def statute (g : CanonGlobal) : String :=
  "Ley113 arts154-157,189-193: registered inland vessel, full-year possession; art191 defence/internal-order exemption; " ++
  (if g.year == 2026 then "Ley181 (2026) arts45(h),73.1/3: fixed inland tariff and 5% payment benefit through28February"
   else "Ley174 (2025) art61(h),FinalSixth: fixed inland tariff; art158 repealed; art89.2 benefit applies to land transport")

def charges (g : CanonGlobal) : List Charge :=
  (lines g).flatMap fun (i,j) =>
    if (issue g j).isSome then []
    else let amount := if exempt j then 0 else (tariff j).getD 0
         [charge .useOfGoods "Impuesto sobre la Propiedad o Posesión de Embarcaciones (interiores)" amount id
           (fun b => divR .down (b * (paymentFactor g j).getD 10000) BP)
           (event := s!"asset {i + 1}") (statute := statute g)]

def unsupported (g : CanonGlobal) : List String :=
  (lines g).flatMap fun (i,j) =>
    if strField j "cuVesselRegistrationGroup" == "maritime" then [] else match issue g j with
    | none => []
    | some why => [s!"5200 asset {i + 1}: {why}; vessel amount not computed"]

def family : Family :=
  { name := "5200 propiedad o posesion de embarcaciones interiores", covers := [.useOfGoods], run := fun _ g _ => charges g }

end CuGlobal.InlandVessels
