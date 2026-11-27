import UsGlobal.Pit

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

/-- Only an expressly ordinary, full-year Indiana passenger registration due in 2026. -/
def charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  (match g.raw.getObjValD "assets" with | .arr a => a.toList | _ => []).zipIdx.filterMap fun (a, i) =>
    if strField a "kind" != "vehicle" || strField a "region" != "IN"
        || strField a "usInVehicleCategory" != "passenger"
        || !boolField a "usInFullAnnualExcise"
        || !boolField a "usInNoCreditOrExemption"
        || !has a "usInOriginalRetailPrice"
        || !has a "usInModelYear"
        || !has a "usInVehicleAge" then none
    else
      let age := 2026 - intField a "usInModelYear"
      if age != intField a "usInVehicleAge" then none else
      (amount? (intField a "usInOriginalRetailPrice") age).map fun due =>
        flatCharge .useOfGoods "Indiana annual passenger vehicle excise" due
          (event := s!"asset {i + 1}") (level := .state)
          (statute := "Indiana BMV, Excise Tax Information, current passenger schedule fetched 2026-11-27; 17 original-retail-price classes and age 0..9+ amounts; full annual Indiana registration, 2026")

#guard amount? 0 0 == some 12
#guard amount? 1499 0 == some 12
#guard amount? 1500 0 == some 36
#guard amount? 2249 0 == some 36
#guard amount? 2250 0 == some 50
#guard amount? 42500 0 == some 532
#guard amount? 42500 12 == some 50
#guard amount? (-1) 0 == none

end UsGlobal.IndianaVehicle
