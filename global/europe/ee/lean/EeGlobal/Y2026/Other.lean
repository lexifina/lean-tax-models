import EeGlobal.Other

/-!
# EE 2026: mootorsõidukimaks (research entry 6; MSMS § 12 (10) wired by ownee)
RT consolidated text in force 1.1-31.12.2026 (`rt_msms_114112025027.html`, sha256
`ca3710fc52b4fea20e1537a6edf0b145050d0a95fec80e83cfc43f97d5f59b30`): §§ 11, 13, 14, 15 identical to the 2025 text;
§ 12 gains (10) (RT I, 14.11.2025, 19): "M1-kategooria mootorsõiduk, millel on rohkem kui seitse istekohta,
maksustatakse N1-kategooria mootorsõiduki maksumääraga": a car with more than seven seats is taxed by the N1 rules.
-/

namespace EeGlobal.Y2026.Other
open TaxKernel TaxKernel.Global EeGlobal EeGlobal.Other

/-- § 12 (10) from 1.1.2026: an M1 with more than seven seats is read as N1 -/
def seats8 (v : Vehicle) : Vehicle := if v.kind == "car" && 7 < v.seats then { v with kind := "van" } else v

def rewriteVehJ (kindKey : String) (j : Lean.Json) : Lean.Json :=
  let k := strField j "vehicleKind" (strField j kindKey "car")
  if k == "car" && 7 < intField j "seats" (-1) then
    match j with
    | .obj _ => (j.setObjVal! "vehicleKind" (Lean.Json.str "van")).setObjVal! kindKey (Lean.Json.str "van")
    | _ => j
  else j

/-- Rewrites 8+-seat M1 vehicles in `g.raw` (`assets` of kind `vehicle` and `company.vehicles`) to N1 (`van`) for 2026. -/
def prep26 (g : CanonGlobal) : CanonGlobal :=
  if !(g.vehicles.any (fun v => v.kind == "car" && 7 < v.seats)) then g else
  let r1 := match g.raw.getObjVal? "assets" with
    | .ok (.arr a) => g.raw.setObjVal! "assets" (Lean.Json.arr (a.map fun x =>
        if strField x "kind" == "vehicle" then rewriteVehJ "vehicleKind" x else x))
    | _ => g.raw
  let r2 := match r1.getObjVal? "company" with
    | .ok co => match co.getObjVal? "vehicles" with
      | .ok (.arr vs) => r1.setObjVal! "company" (co.setObjVal! "vehicles" (Lean.Json.arr (vs.map (rewriteVehJ "kind"))))
      | _ => r1
    | _ => r1
  match parseGlobal r2 with
  | .ok g2 => g2
  | .error _ => g

/-- Mootorsõidukimaksu seadus § 14 (1) (RT I, 14.11.2025, 27, in force 2026): the factor is « 0,92, kui
mootorsõiduki esmase registreerimise kuupäevast on maksustamisperioodi alguse kuupäevaks möödunud vähemalt 5
aastat », 0,84 at « vähemalt 6 aastat », and so on. The period starts on 1 January, so a vehicle first registered
during calendar year R has completed (year - R - 1) years by then: 5 years have passed from calendar difference 6.
The input states the year of first registration only; every date in it but 1 January gives this count. -/
def mvtAge26 : List (Int × Int) := mvtAge.map (fun (a, f) => (a + 1, f))
def mvt26 : List VehicleTax := mvt25.map (fun t => if t.ageFactors.isEmpty then t else { t with ageFactors := mvtAge26 })
def families : List Family := [mvtF mvt26 prep26]
def notes26 (_g : CanonGlobal) : List String := []

-- 2026: an 8-seat petrol car of 260 g/km, 3 years: N1 rules 50 + 46 x 3 + 10 x 3,5 = 223 (2025, M1: 50 + 99 + 175 + 240 = 564)
#guard mvtSum mvt25 2026 (seats8 { kind := "car", fuel := .petrol, co2GKm := 260, seats := 8, firstRegYear := 2023 }) == 223
#guard mvtSum mvt25 2025 { kind := "car", fuel := .petrol, co2GKm := 260, seats := 8, firstRegYear := 2023 } == 564
#guard mvtSum mvt25 2026 (seats8 { kind := "car", fuel := .petrol, co2GKm := 160, massKg := 1500, seats := 5, firstRegYear := 2024 }) == 184
-- § 14 (1) 1): first registered in 2020, on 1.1.2026 five full years have passed, not six: 50 + 0,92 x 99 = 141
#guard mvtSum mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 150, massKg := 1590, firstRegYear := 2020 } == 141
#guard mvtSum mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 150, massKg := 1590, firstRegYear := 2021 } == 149

end EeGlobal.Y2026.Other
