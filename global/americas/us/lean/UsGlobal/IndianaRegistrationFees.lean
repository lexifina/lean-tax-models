import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Indiana vehicle registration fees, 2026 (IC 9-18.1-5; IC 9-18.1-5-12) 

`IndianaVehicle` charges the annual vehicle excise; the registration fee charged with it was not modelled.

Official text read: Indiana BMV "Fee Chart" (in.gov/bmv/files/Fee_Chart.pdf, "Revised 1/1/26", sha256 7a03c4ff0e07e103,
read 4 Dec 2026 from the laptop route): "Vehicle Registration (No Proration) Passenger motor vehicle $21.35
Recreational vehicle $29.35 Truck ≤ 11,000 pounds, for hire bus, mini truck $30.35 Motorcycle or motor driven cycle
$26.35"; "Transportation Infrastructure Improvement Fee $15.00 Electric Vehicle Supplemental Fee $242.00 Hybrid Vehicle
Supplemental Fee $81.00".

Input: a vehicle asset (`kind` "vehicle", `region` "IN", top-level `assets` or `household.assets`) with
`usInVehicleCategory` passenger / rv / truck (≤ 11,000 lb) / motorcycle and optional `fuel` electric / hybrid.
The $15 transportation infrastructure improvement fee is charged on passenger vehicles only (the chart gives one
amount); heavier trucks, trailers and proration are left out.
-/
namespace UsGlobal.IndianaRegistrationFees
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

/-- Registration fee in cents by category. -/
def feeCents (cat : String) : Option Int :=
  if cat == "passenger" then some 2135
  else if cat == "rv" || cat == "recreational" || cat == "recreational_vehicle" then some 2935
  else if cat == "truck" || cat == "light_truck" then some 3035
  else if cat == "motorcycle" then some 2635
  else none

def charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let topAssets := match g.raw.getObjValD TaxKernel.K.«assets».name with | .arr a => a.toList | _ => []
  let hhAssets := match (g.raw.getObjValD TaxKernel.K.«household».name).getObjValD TaxKernel.K.«assets».name with | .arr a => a.toList | _ => []
  (topAssets ++ hhAssets).zipIdx.flatMap fun (a, i) =>
    if TaxKernel.K.«kind».str a != "vehicle" || TaxKernel.K.«region».str a != "IN" then [] else
    let cat := (TaxKernel.K.«usInVehicleCategory».str a).toLower
    match feeCents cat with
    | none => []
    | some c =>
      let fuel := (TaxKernel.K.«fuel».str a).toLower
      let supp : Int := if fuel == "electric" || fuel == "ev" then 24200 else if fuel == "hybrid" then 8100 else 0
      let tiif : Int := if cat == "passenger" then 1500 else 0
      [flatCharge .useOfGoods "Indiana vehicle registration fee" (divR .halfUp (c + tiif + supp) 100)
        (event := s!"asset {i + 1}") (level := .state)
        (statute := s!"IC 9-18.1-5; BMV Fee Chart (rev. 1/1/26): {cat} registration {c} cents{if tiif > 0 then " + transportation infrastructure improvement fee 1500 cents" else ""}{if supp > 0 then s!" + {fuel} vehicle supplemental fee {supp} cents" else ""}; 2026")]

def family : Family :=
  { name := "1348 Indiana vehicle registration fees 2026",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.IndianaRegistrationFees
