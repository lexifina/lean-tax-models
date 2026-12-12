import NoGlobal.Other
import TaxKernel.Global2

/-!
# NO 2026: trafikkforsikringsavgift (builder B12)

Stortingsvedtak om avgift på trafikkforsikringer for 2026 (FOR-2025-12-18-2756, vedtatt 18.12.2025, kunngjort 22.12.2025,
not amended; Lovdata text kept in `y2026/research/src/no/stv_2025-12-18-2756.html`) § 2, kroner per day by group and by
the date the contract is taken out or has its hovedforfall: before 1 March 2025 / 1 March 2025 to February 2026 / from
1 March 2026: group a 7,60 / 6,38 / 6,52; d 5,23 / 5,39 / 5,51; e 0,37 / 0,38 / 0,39; f 8,70 / 8,96 / 9,16.
The legacy calculation uses the middle column for 365 days. Verified ordinary electric vans and diesel cars and
vans use actual policy dates. The final 2026 column for group g is zero, strictly below 1 785 kg registered unladen weight.
-/

namespace NoGlobal.Y2026.Vehicles
open TaxKernel TaxKernel.Global NoGlobal.Other

def st26 (grp rate : String) : String :=
  "Stortingsvedtak om avgift på trafikkforsikringer 2026 (FOR-2025-12-18-2756) § 2, avgiftsgruppe " ++ grp ++ ": " ++ rate ++
    " kr per day (contract with hovedforfall from 1 March 2025 to February 2026)"

/-- daily rates in øre x 365 (multiplierBp 100: kroner), the 2025 rules with the 2026 middle column -/
def tfa26 : List VehicleTax :=
  [p11noT ["car", "van", "motorcycle"] [] [(.age, 29, VehicleTax.noBound)] 38 (st26 "e nr. 10 (30 years or older)" "0,38"),
   p11noT ["car", "van"] [.electric, .hydrogen] [] 896 (st26 "f (electricity only, incl. fuel cells)" "8,96"),
   p11noT ["car", "van"] [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other] [] 638 (st26 "a" "6,38"),
   p11noT ["motorcycle"] [] [] 539 (st26 "d" "5,39")]

def tfaF26 : Family :=
  { name := "5200 Trafikkforsikringsavgift (pass 11)", covers := [.useOfGoods],
    run := fun _ g _ => trafficInsuranceCharges tfa26 g }

def families : List Family := [tfaF26]

def notes26 (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown "Trafikkforsikringsavgift" tfa26 g).isEmpty then ["5200 Trafikkforsikringsavgift: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if !(vehicleTaxUnmatched "Trafikkforsikringsavgift" tfa26 g).isEmpty then ["5200 Trafikkforsikringsavgift: a vehicle no rule reaches: tractors, mopeds, motor equipment and other groups (grade C)"] else [])
  ++ (if hasUndatedTrafficInsurance g then ["5200 trafikkforsikringsavgift: the insurance contract is taken as renewed on 1 January 2026 (column 'fra 1. mars 2025 t.o.m. februar 2026' all year); a contract taken out or renewed from 1 March 2026 pays the last column (group a 6,52) (grade C for the split)"] else [])
  ++ (if hasUnverifiedDieselTrafficInsurance g then ["5200 trafikkforsikringsavgift: a diesel vehicle is taken as having a factory-fitted particle filter (group a, not b)"] else [])

-- every changed amount (floor of øre x 365 / 100, as the 2025 guards round)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p11amt tfa26 { kind := "car", fuel := .petrol, firstRegYear := 2020 } == 2328
#guard p11amt tfa26 { kind := "car", fuel := .electric, firstRegYear := 2023 } == 3270
#guard p11amt tfa26 { kind := "car", fuel := .petrol, firstRegYear := 1990 } == 138
#guard p11amt tfa26 { kind := "motorcycle", fuel := .petrol, firstRegYear := 2015 } == 1967
-- the year boundary: the same vehicles through the 2025 rules
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p11amt p11noTfa { kind := "car", fuel := .petrol, firstRegYear := 2020 } == 2774
#guard p11amt p11noTfa { kind := "car", fuel := .electric, firstRegYear := 2023 } == 3175
-- same groups, same order, same family name as 2025
#guard tfa26.map (·.kinds) == p11noTfa.map (·.kinds)
#guard tfa26.map (·.fuels) == p11noTfa.map (·.fuels)
#guard tfaF26.name == "5200 Trafikkforsikringsavgift (pass 11)"

end NoGlobal.Y2026.Vehicles
