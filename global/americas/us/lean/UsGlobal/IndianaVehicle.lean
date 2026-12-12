import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Indiana annual passenger vehicle excise, registration year 2026

Official Indiana BMV, Excise Tax Information,
https://www.in.gov/bmv/fees-taxes/vehicle-registration-fees-and-taxes/excise-tax-information
page metadata published/modified 2026-05-08T16:20:40-04:00, fetched 2026-11-27 UTC,
SHA256 37955788bde95c14925d455abcdebe8b190ecd83bb25eb0d612fef2e8e35ed95.
The BMV states: "The excise tax amount is based on the vehicle class and age. The age of a vehicle is
determined by subtracting the model year from the calendar year that the vehicle is due to be registered.
The class of a vehicle is based on the vehicle value as determined by the manufacturer’s original retail price."
The published passenger table has ages 0 through 9+ and 17 price classes. Each row below retains its
published price words and ten dollar-amount words. Registration fees and county/municipal wheel tax are separate.

The held page establishes the schedule published during 2026. No 2025 passenger schedule has been read;
this family returns no charge on the 2025 key.
-/

namespace UsGlobal.IndianaVehicle
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

/-- Upper original retail price (none means open ended), then annual dollars by BMV age column 0..9+. -/
def amounts : List (Option Int × List Int) := [
  -- "CLASS 1 Price: $0 to $1,499"; Age 0..9+: "$12", "$12", "$12", "$12", "$12", "$12", "$12", "$12", "$12", "$12".
  (some 1499, [12, 12, 12, 12, 12, 12, 12, 12, 12, 12]),
  -- "CLASS 2 Price: $1,500 to $2,249"; Age 0..9+: "$36", "$30", "$27", "$24", "$18", "$12", "$12", "$12", "$12", "$12".
  (some 2249, [36, 30, 27, 24, 18, 12, 12, 12, 12, 12]),
  -- "CLASS 3 Price: $2,250 to $2,999"; Age 0..9+: "$50", "$50", "$42", "$33", "$24", "$18", "$12", "$12", "$12", "$12".
  (some 2999, [50, 50, 42, 33, 24, 18, 12, 12, 12, 12]),
  -- "CLASS 4 Price: $3,000 to $3,999"; Age 0..9+: "$50", "$50", "$50", "$50", "$48", "$36", "$24", "$18", "$12", "$12".
  (some 3999, [50, 50, 50, 50, 48, 36, 24, 18, 12, 12]),
  -- "CLASS 5 Price: $4,000 to $5,499"; Age 0..9+: "$66", "$57", "$50", "$50", "$50", "$50", "$42", "$24", "$12", "$12".
  (some 5499, [66, 57, 50, 50, 50, 50, 42, 24, 12, 12]),
  -- "CLASS 6 Price: $5,500 to $6,999"; Age 0..9+: "$84", "$74", "$63", "$52", "$50", "$50", "$49", "$30", "$18", "$12".
  (some 6999, [84, 74, 63, 52, 50, 50, 49, 30, 18, 12]),
  -- "CLASS 7 Price: $7,000 to $8,499"; Age 0..9+: "$103", "$92", "$77", "$64", "$52", "$50", "$50", "$40", "$21", "$12".
  (some 8499, [103, 92, 77, 64, 52, 50, 50, 40, 21, 12]),
  -- "CLASS 8 Price: $8,500 to $9,999"; Age 0..9+: "$123", "$110", "$93", "$78", "$64", "$50", "$50", "$50", "$34", "$12".
  (some 9999, [123, 110, 93, 78, 64, 50, 50, 50, 34, 12]),
  -- "CLASS 9 Price: $10,000 to $12,499"; Age 0..9+: "$150", "$134", "$115", "$98", "$82", "$65", "$52", "$50", "$40", "$12".
  (some 12499, [150, 134, 115, 98, 82, 65, 52, 50, 40, 12]),
  -- "CLASS 10 Price: $12,500 to $14,999"; Age 0..9+: "$172", "$149", "$130", "$112", "$96", "$79", "$65", "$53", "$50", "$12".
  (some 14999, [172, 149, 130, 112, 96, 79, 65, 53, 50, 12]),
  -- "CLASS 11 Price: $15,000 to $17,999"; Age 0..9+: "$207", "$179", "$156", "$135", "$115", "$94", "$78", "$64", "$50", "$21".
  (some 17999, [207, 179, 156, 135, 115, 94, 78, 64, 50, 21]),
  -- "CLASS 12 Price: $18,000 to $21,999"; Age 0..9+: "$250", "$217", "$189", "$163", "$139", "$114", "$94", "$65", "$50", "$26".
  (some 21999, [250, 217, 189, 163, 139, 114, 94, 65, 50, 26]),
  -- "CLASS 13 Price: $22,000 to $24,999"; Age 0..9+: "$300", "$260", "$225", "$184", "$150", "$121", "$96", "$65", "$50", "$30".
  (some 24999, [300, 260, 225, 184, 150, 121, 96, 65, 50, 30]),
  -- "CLASS 14 Price: $25,000 to $29,999"; Age 0..9+: "$350", "$304", "$265", "$228", "$195", "$160", "$132", "$91", "$50", "$36".
  (some 29999, [350, 304, 265, 228, 195, 160, 132, 91, 50, 36]),
  -- "CLASS 15 Price: $30,000 to $34,999"; Age 0..9+: "$406", "$353", "$307", "$257", "$210", "$169", "$134", "$91", "$50", "$42".
  (some 34999, [406, 353, 307, 257, 210, 169, 134, 91, 50, 42]),
  -- "CLASS 16 Price: $35,000 to $42,499"; Age 0..9+: "$469", "$407", "$355", "$306", "$261", "$214", "$177", "$129", "$63", "$49".
  (some 42499, [469, 407, 355, 306, 261, 214, 177, 129, 63, 49]),
  -- "CLASS 17 Price: $42,500 and over"; Age 0..9+: "$532", "$461", "$398", "$347", "$296", "$242", "$192", "$129", "$63", "$50".
  (none, [532, 461, 398, 347, 296, 242, 192, 129, 63, 50])
 ]

def amount? (price age : Int) : Option Int :=
  if price < 0 then none else if age < 0 then none else
  match amounts.find? (fun (upper, _) =>
    match upper with | some limit => decide (price ≤ limit) | none => true) with
  | none => none
  | some (_, row) => row[(if age ≥ 9 then 9 else age.toNat)]?

def has (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with | .ok .null => false | .ok _ => true | .error _ => false


/-- Indiana annual recreational vehicle excise tax (IC 6-6-5.1), registration year 2026.
Official Indiana BMV, Excise Tax Information,
https://www.in.gov/bmv/fees-taxes/vehicle-registration-fees-and-taxes/excise-tax-information
(Copyright 2026 State of Indiana, fetched 2026-12-04 UTC,
SHA256 22c2c2e91707d915296211a0e7e8e71f1d5539261ab6e2ca490646a13283b116).
Operative text: "Recreational Vehicle Excise Tax — The excise tax amount is based on the vehicle class and age.
The age of a vehicle is determined by subtracting the model year from the calendar year in which the vehicle
is due to be registered. The class of a vehicle is based on the vehicle value as determined by the
manufacturer’s original retail price."
Conditions: (1) registration year 2026 [modelled]; (2) kind="vehicle", region="IN", usInVehicleCategory in
{"rv","recreational","recreational_vehicle"} [input flags]; (3) full annual excise with no credits or exemptions
(usInFullAnnualExcise=true, usInNoCreditOrExemption=true) [input flags]; (4) original retail price and model year
(and matching usInVehicleAge if supplied) [modelled]; (5) partial-year proration and credits/exemptions
[not modelled]. -/
def rvAmounts : List (Option Int × List Int) := [
  -- "CLASS 1 Price: $0 to $2,249"; Age 0..9+: "$15", "$12", "$12", "$12", "$12", "$12", "$12", "$12", "$12", "$12".
  (some 2249, [15, 12, 12, 12, 12, 12, 12, 12, 12, 12]),
  -- "CLASS 2 Price: $2,250 to $3,999"; Age 0..9+: "$36", "$31", "$26", "$20", "$15", "$12", "$12", "$12", "$12", "$12".
  (some 3999, [36, 31, 26, 20, 15, 12, 12, 12, 12, 12]),
  -- "CLASS 3 Price: $4,000 to $6,999"; Age 0..9+: "$50", "$43", "$35", "$28", "$20", "$15", "$12", "$12", "$12", "$12".
  (some 6999, [50, 43, 35, 28, 20, 15, 12, 12, 12, 12]),
  -- "CLASS 4 Price: $7,000 to $9,999"; Age 0..9+: "$59", "$51", "$41", "$38", "$34", "$26", "$16", "$13", "$12", "$12".
  (some 9999, [59, 51, 41, 38, 34, 26, 16, 13, 12, 12]),
  -- "CLASS 5 Price: $10,000 to $14,999"; Age 0..9+: "$103", "$91", "$75", "$62", "$53", "$41", "$32", "$21", "$13", "$12".
  (some 14999, [103, 91, 75, 62, 53, 41, 32, 21, 13, 12]),
  -- "CLASS 6 Price: $15,000 to $21,999"; Age 0..9+: "$164", "$148", "$131", "$110", "$89", "$68", "$53", "$36", "$23", "$12".
  (some 21999, [164, 148, 131, 110, 89, 68, 53, 36, 23, 12]),
  -- "CLASS 7 Price: $22,000 to $29,999"; Age 0..9+: "$241", "$212", "$185", "$161", "$131", "$108", "$86", "$71", "$35", "$12".
  (some 29999, [241, 212, 185, 161, 131, 108, 86, 71, 35, 12]),
  -- "CLASS 8 Price: $30,000 to $42,499"; Age 0..9+: "$346", "$302", "$261", "$223", "$191", "$155", "$126", "$97", "$48", "$17".
  (some 42499, [346, 302, 261, 223, 191, 155, 126, 97, 48, 17]),
  -- "CLASS 9 Price: $42,500 to $49,999"; Age 0..9+: "$470", "$412", "$360", "$307", "$253", "$204", "$163", "$116", "$55", "$25".
  (some 49999, [470, 412, 360, 307, 253, 204, 163, 116, 55, 25]),
  -- "CLASS 10 Price: $50,000 to $59,999"; Age 0..9+: "$667", "$572", "$507", "$407", "$341", "$279", "$224", "$154", "$70", "$33".
  (some 59999, [667, 572, 507, 407, 341, 279, 224, 154, 70, 33]),
  -- "CLASS 11 Price: $60,000 to $69,999"; Age 0..9+: "$879", "$763", "$658", "$574", "$489", "$400", "$317", "$214", "$104", "$46".
  (some 69999, [879, 763, 658, 574, 489, 400, 317, 214, 104, 46]),
  -- "CLASS 12 Price: $70,000 to $79,999"; Age 0..9+: "$1,045", "$907", "$782", "$682", "$581", "$475", "$377", "$254", "$123", "$55".
  (some 79999, [1045, 907, 782, 682, 581, 475, 377, 254, 123, 55]),
  -- "CLASS 13 Price: $80,000 to $89,999"; Age 0..9+: "$1,235", "$1,072", "$924", "$806", "$687", "$562", "$445", "$300", "$146", "$64".
  (some 89999, [1235, 1072, 924, 806, 687, 562, 445, 300, 146, 64]),
  -- "CLASS 14 Price: $90,000 to $99,999"; Age 0..9+: "$1,425", "$1,236", "$1,066", "$929", "$793", "$648", "$514", "$346", "$168", "$74".
  (some 99999, [1425, 1236, 1066, 929, 793, 648, 514, 346, 168, 74]),
  -- "CLASS 15 Price: $100,000 to $149,999"; Age 0..9+: "$1,615", "$1,401", "$1,208", "$1,053", "$898", "$734", "$582", "$392", "$190", "$84".
  (some 149999, [1615, 1401, 1208, 1053, 898, 734, 582, 392, 190, 84]),
  -- "CLASS 16 Price: $150,000 to $199,999"; Age 0..9+: "$1,805", "$1,566", "$1,350", "$1,177", "$1,004", "$821", "$651", "$439", "$213", "$94".
  (some 199999, [1805, 1566, 1350, 1177, 1004, 821, 651, 439, 213, 94]),
  -- "CLASS 17 Price: $200,000 and over"; Age 0..9+: "$2,375", "$2,060", "$1,777", "$1,549", "$1,321", "$1,080", "$856", "$577", "$280", "$123".
  (none, [2375, 2060, 1777, 1549, 1321, 1080, 856, 577, 280, 123])
]

def rvAmount? (price age : Int) : Option Int :=
  if price < 0 then none else if age < 0 then none else
  match rvAmounts.find? (fun (upper, _) =>
    match upper with | some limit => decide (price ≤ limit) | none => true) with
  | none => none
  | some (_, row) => row[(if age ≥ 9 then 9 else age.toNat)]?

/-- Expressly ordinary, full-year Indiana passenger vehicle (IC 6-6-5) or recreational vehicle (IC 6-6-5.1)
registration due in 2026. Accepts assets at top-level `assets` or nested under `household.assets`. -/
def charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let topAssets := match g.raw.getObjValD TaxKernel.K.«assets».name with | .arr a => a.toList | _ => []
  let hhAssets := match (g.raw.getObjValD TaxKernel.K.«household».name).getObjValD TaxKernel.K.«assets».name with | .arr a => a.toList | _ => []
  (topAssets ++ hhAssets).zipIdx.filterMap fun (a, i) =>
    if TaxKernel.K.«kind».str a != "vehicle" || TaxKernel.K.«region».str a != "IN"
        || !TaxKernel.K.«usInFullAnnualExcise».bool a
        || !TaxKernel.K.«usInNoCreditOrExemption».bool a
        || !TaxKernel.K.«usInOriginalRetailPrice».has a
        || !TaxKernel.K.«usInModelYear».has a then none
    else
      let cat := (TaxKernel.K.«usInVehicleCategory».str a).toLower
      let age := 2026 - TaxKernel.K.«usInModelYear».int a
      if cat == "passenger" then
        if !TaxKernel.K.«usInVehicleAge».has a || age != TaxKernel.K.«usInVehicleAge».int a then none else
        (amount? (TaxKernel.K.«usInOriginalRetailPrice».int a) age).map fun due =>
          flatCharge .useOfGoods "Indiana annual passenger vehicle excise" due
            (event := s!"asset {i + 1}") (level := .state)
            (statute := "Indiana BMV, Excise Tax Information, current passenger schedule fetched 2026-11-27; 17 original-retail-price classes and age 0..9+ amounts; full annual Indiana registration, 2026")
      else if cat == "rv" || cat == "recreational" || cat == "recreational_vehicle" then
        if TaxKernel.K.«usInVehicleAge».has a && age != TaxKernel.K.«usInVehicleAge».int a then none else
        (rvAmount? (TaxKernel.K.«usInOriginalRetailPrice».int a) age).map fun due =>
          flatCharge .useOfGoods "Indiana annual recreational vehicle excise" due
            (event := s!"asset {i + 1}") (level := .state)
            (statute := "Indiana BMV, Excise Tax Information (IC 6-6-5.1), 2026 recreational vehicle schedule fetched 2026-12-04; 17 original-retail-price classes ($0-$200,000+) and age 0..9+ amounts; full annual Indiana registration, 2026")
      else none

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rvAmount? 0 0 == some 15
#guard rvAmount? 2249 0 == some 15
#guard rvAmount? 2250 0 == some 36
#guard rvAmount? 55000 2 == some 507
#guard rvAmount? 200000 0 == some 2375
#guard rvAmount? 250000 12 == some 123
#guard rvAmount? (-1) 0 == none
#guard amount? 0 0 == some 12
#guard amount? 1499 0 == some 12
#guard amount? 1500 0 == some 36
#guard amount? 2249 0 == some 36
#guard amount? 2250 0 == some 50
#guard amount? 42500 0 == some 532
#guard amount? 42500 12 == some 50
#guard amount? (-1) 0 == none

end UsGlobal.IndianaVehicle
