import EeGlobal.Other

/-!
# EE 2026: mootorsõidukimaks (research entry 6)
RT consolidated text in force 1.1-31.12.2026 (114112025027): §§ 11, 13, 14, 15 identical to the 2025 text; § 12 gains (10)
(RT I, 14.11.2025, 19): "M1-kategooria mootorsõiduk, millel on rohkem kui seitse istekohta, maksustatakse N1-kategooria
mootorsõiduki maksumääraga": a car with more than seven seats is taxed by the N1 rules.
-/

namespace EeGlobal.Y2026.Other
open TaxKernel TaxKernel.Global EeGlobal EeGlobal.Other

/-- § 12 (10) from 1.1.2026: an M1 with more than seven seats is read as N1 -/
def seats8 (v : Vehicle) : Vehicle := if v.kind == "car" && 7 < v.seats then { v with kind := "van" } else v
/-- `CanonGlobal.vehicles` is derived from the input, so § 12 (10) is not applied to the charges: a car with more than
seven seats is charged at the M1 rates (upper bound, B; `seats8` gives the N1 reading checked below) -/
def families : List Family := [mvtF mvt25 id]
def notes26 (g : CanonGlobal) : List String :=
  if g.vehicles.any (fun v => v.kind == "car" && 7 < v.seats) then ["5200 mootorsõidukimaks 2026: § 12 (10) (a car with more than seven seats taxed at the N1 rate) not applied: M1 rates charged (upper bound)"] else []

-- 2026: an 8-seat petrol car of 260 g/km, 3 years: N1 rules 50 + 46 x 3 + 10 x 3,5 = 223 (2025, M1: 50 + 99 + 175 + 240 = 564)
#guard mvtSum mvt25 2026 (seats8 { kind := "car", fuel := .petrol, co2GKm := 260, seats := 8, firstRegYear := 2023 }) == 223
#guard mvtSum mvt25 2025 { kind := "car", fuel := .petrol, co2GKm := 260, seats := 8, firstRegYear := 2023 } == 564
#guard mvtSum mvt25 2026 (seats8 { kind := "car", fuel := .petrol, co2GKm := 160, massKg := 1500, seats := 5, firstRegYear := 2024 }) == 184

end EeGlobal.Y2026.Other
