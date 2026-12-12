import HuGlobal.Other

/-!
# HU 2026: gépjárműadó on cars and cégautóadó (builder 5, research c2025/hu.json entry 8)
* Gjt. 7/A. §: NAV 'Belföldi gépjárműadó 2026. évre valorizált mértéke' (2025.10.27): per kW by age 375 / 325 / 250 /
  205 / 150 Ft (2025: 360 / 310 / 240 / 195 / 145).
* Gjt. 17/E. § (2): NAV 'Cégautóadó 2026. évre valorizált mértéke' (2025.10.27): 0-50 kW 38 500 / 20 000 / 17 500,
  51-90 kW 51 000 / 25 000 / 20 000, 91-120 kW 76 000 / 51 000 / 25 000, above 120 kW 101 000 / 76 000 / 51 000 Ft a month.
-/

namespace HuGlobal.Y2026.Other
open TaxKernel TaxKernel.Global HuGlobal HuGlobal.Other

def gjtSt : String := "Gjt. 7. § (1), 7/A. § (NAV 2026. évre valorizált mértéke, 2025.10.27)"
def gjtVeh26 : List VehicleTax :=
  (p11huVeh.take 1) ++
  [p11huRow (-1) 3 375 (gjtSt ++ ": the year of manufacture and the 3 following, 375 Ft/kW"),
   p11huRow 3 7 325 (gjtSt ++ ": 4th-7th year, 325 Ft/kW"),
   p11huRow 7 11 250 (gjtSt ++ ": 8th-11th year, 250 Ft/kW"),
   p11huRow 11 15 205 (gjtSt ++ ": 12th-15th year, 205 Ft/kW"),
   p11huRow 15 VehicleTax.noBound 150 (gjtSt ++ ": from the 16th year, 150 Ft/kW")]
def cegVeh26 : List VehicleTax :=
  cegVeh [[38500, 20000, 17500], [51000, 25000, 20000], [76000, 51000, 25000], [101000, 76000, 51000]] "Gjt. 17/E. § (1)-(2), 1. melléklet as indexed for 2026 (NAV, 2025.10.27)"
set_option linter.unusedVariables false in
def gjtFamilies : List Family :=
  [{ name := "5200 Gépjárműadó (pass 11)", covers := [.useOfGoods],
     run := fun args g prev => vehicleTaxCharges gjtVeh26 g (firstOnly := true) }]
def cegFamilies : List Family := [cegF cegVeh26]
def notes26 (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown "Gépjárműadó" gjtVeh26 g).isEmpty then ["5200 Gépjárműadó: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if !(vehicleTaxUnmatched "Gépjárműadó" gjtVeh26 g).isEmpty then ["5200 Gépjárműadó: a vehicle no rule reaches: motorcycles, buses, lorries (7. § (2) per 100 kg), trailers (grade C)"] else [])
  ++ cegNotes cegVeh26 g

-- 2026: 110 kW first registered 2019 (age 7 in 2026: 325 Ft) = 35 750 (2025: age 6, 310 Ft = 34 100); 85 kW from 2022
-- (5th year: 325) = 27 625 (2025: 30 600); cégautóadó 12 x 25 000, 12 x 101 000, 12 x 20 000 (51-90 kW, Euro 6)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amtIn gjtVeh26 2026 { kind := "car", fuel := .petrol, engineKw := 110, firstRegYear := 2019 } == 35750
#guard amtIn p11huVeh 2025 { kind := "car", fuel := .petrol, engineKw := 110, firstRegYear := 2019 } == 34100
#guard amtIn gjtVeh26 2026 { kind := "car", fuel := .diesel, engineKw := 85, firstRegYear := 2022 } == 27625
#guard amtIn gjtVeh26 2026 { kind := "car", fuel := .petrol, engineKw := 100, firstRegYear := 2025 } == 37500
#guard amtIn gjtVeh26 2026 { kind := "car", fuel := .electric, engineKw := 100, firstRegYear := 2025 } == 0
#guard amtIn cegVeh26 2026 { kind := "car", fuel := .petrol, engineKw := 100, euroClass := 6, firstRegYear := 2020 } == 300000
#guard amtIn cegVeh26 2026 { kind := "car", fuel := .petrol, engineKw := 130, euroClass := 0, firstRegYear := 1990 } == 1212000
#guard amtIn cegVeh26 2026 { kind := "car", fuel := .diesel, engineKw := 60, euroClass := 6, firstRegYear := 2020 } == 240000

end HuGlobal.Y2026.Other
