import NlGlobal.Other
import NlGlobal.Y2026.MrbAuthority

/-!
# NL 2026: Motorrijtuigenbelasting (5200), personenauto (builder 2, y2026 S3)

Source: Wet op de motorrijtuigenbelasting 1994 (BWBR0006324), wetten.overheid.nl, geldend van 01-01-2026 t/m 30-06-2026
(`y2026/research/src/nl/mrb-2026.html`) and geldend van 01-07-2026 (`y2026/build/b2/nl_s3/law/mrb-2026-07-01.html`).
* art. 23 lid 1 (per three months): "500 of minder € 21,46 600 € 29,12 700 € 37,00 800 € 48,30 900 tot en met 3200
  € 64,24 € 17,27 ... 3300 en meer € 474,12 € 12,00";
* lid 2 a (diesel): 84,14 / 99,59 / 115,03 / 130,76 / 153,00 + 16,57 per 100 kg; b (other fuels): 98,71 / 118,32 /
  137,95 / 157,54 / 172,08 + 18,22; lid 3 (CNG/LNG): nihil to 800 kg, 19,05 plus 19,05 per 100 kg; lid 4 fijnstof 19 %;
* art. 23b lid 1 (2026 text): only a car driven solely by electricity or hydrogen pays a percentage, "voor het jaar
  2026: 70%". The 2025 three-quarter rate for CO2 above 0 up to 50 g/km is gone: a plug-in hybrid pays the full tax.
* From 2026-07-01 art. 22-23 read "massa rijklaar" for "eigen massa", every band 100 kg higher, amounts unchanged
  (word diff of the two versions); the kentekenregister's massa rijklaar is the eigen massa plus 100 kg, so the tax on
  a car is the same in both halves and the model keeps the eigen massa of the input for the whole year.
-/

namespace NlGlobal.Y2026.Other
open TaxKernel TaxKernel.Global NlGlobal.Other

def base26 (r : Int) : Int :=
  if r ≤ 500 then 2146 else if r ≤ 600 then 2912 else if r ≤ 700 then 3700 else if r ≤ 800 then 4830
  else if r ≤ 3200 then 6424 + 1727 * ((r - 900) / 100) else 47412 + 1200 * ((r - 3300) / 100)
def diesel26 (r : Int) : Int :=
  if r ≤ 500 then 8414 else if r ≤ 600 then 9959 else if r ≤ 700 then 11503 else if r ≤ 800 then 13076
  else 15300 + 1657 * ((r - 900) / 100)
def other26 (r : Int) : Int :=
  if r ≤ 500 then 9871 else if r ≤ 600 then 11832 else if r ≤ 700 then 13795 else if r ≤ 800 then 15754
  else 17208 + 1822 * ((r - 900) / 100)
def gas26 (r : Int) : Int := if r ≤ 800 then 0 else 1905 + 1905 * ((r - 900) / 100)

def veh26 : List VehicleTax :=
  [p10nlCar [.electric, .hydrogen] [(.massKg, p10nlYear base26)] 70
     "Wet MRB 1994 art. 23b lid 1 (2026 text): electricity or hydrogen only, 70 % of the art. 23 tax for 2026",
   p10nlCar [.petrol, .hybrid, .pluginHybrid] [(.massKg, p10nlYear base26)] 100
     "Wet MRB 1994 art. 22 lid 1 b, art. 23 lid 1 (2026 text; benzine: no brandstoftoeslag, lid 2)",
   p10nlCar [.diesel] [(.massKg, p10nlYear base26), (.massKg, p10nlYear diesel26)] 119
     "Wet MRB 1994 art. 23 lid 1, 2 a, 4, 5 (2026 text): brandstoftoeslag diesel and fijnstoftoeslag 19 % (presumed for a first admission before 1 September 2009)" (t := 2008),
   p10nlCar [.diesel] [(.massKg, p10nlYear base26), (.massKg, p10nlYear diesel26)] 100
     "Wet MRB 1994 art. 23 lid 1, 2 a (2026 text): brandstoftoeslag diesel" (f := 2009),
   p10nlCar [.cng] [(.massKg, p10nlYear base26), (.massKg, p10nlYear gas26)] 100 "Wet MRB 1994 art. 23 lid 1, 3 (2026 text): CNG/LNG",
   p10nlCar [.other] [(.massKg, p10nlYear base26), (.massKg, p10nlYear other26)] 100 "Wet MRB 1994 art. 23 lid 1, 2 b (2026 text): other fuels"]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5200 Motorrijtuigenbelasting (pass 10)", covers := [.useOfGoods],
     run := fun args g prev => vehicleTaxCharges (NlGlobal.Y2026.MrbAuthority.rules ++ veh26) g (firstOnly := true) }]

/-- 2026 (builder 5, research I c2025/nl.json entry 8): Wet BPM 1992 art. 9 lid 1 (BWBR0005806 version 2026-01-01_0):
€ 687 / 841 / 2 727 / 9 786 / 14 538 plus € 2 / 82 / 181 / 297 / 594 per g/km above 0 / 77 / 100 / 139 / 155 g/km;
diesel € 114,83 per g/km above 69 g/km. -/
def bpm26 : QtyTable := { steps := [(0, 200), (77, 8200), (100, 18100), (139, 29700), (155, 59400)], den := 100 }
def bpmDiesel26 : QtyTable := { steps := [(69, 11483)], den := 100 }
def bpmVeh26 : List VehicleTax :=
  [{ name := NlGlobal.Other.bpmName, kinds := ["car"], occasion := .registration, regFrom := 2026, regTo := 2026, fuels := [.petrol, .electric, .hybrid, .pluginHybrid, .lpg, .cng, .hydrogen, .other],
     fixed := 687, parts := [(.co2GKm, bpm26)],
     statute := "Wet BPM 1992 art. 9 lid 1 (versie 2026-01-01): € 687 / 841 / 2 727 / 9 786 / 14 538 + € 2 / 82 / 181 / 297 / 594 per g/km CO2 above 0 / 77 / 100 / 139 / 155 g/km" },
   { name := NlGlobal.Other.bpmName, kinds := ["car"], occasion := .registration, regFrom := 2026, regTo := 2026, fuels := [.diesel],
     fixed := 687, parts := [(.co2GKm, bpm26), (.co2GKm, bpmDiesel26)],
     statute := "Wet BPM 1992 art. 9 lid 1 (versie 2026-01-01): the personenauto table + € 114,83 per g/km CO2 above 69 g/km (diesel)" }]

def bpmF26 : Family :=
  { name := "5200 BPM (personenauto)", covers := [.useOfGoods],
    run := fun _ g _ => vehicleTaxCharges bpmVeh26 g (firstOnly := true) }

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown "Motorrijtuigenbelasting" veh26 g).isEmpty then ["5200 Motorrijtuigenbelasting: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if !(vehicleTaxUnmatched "Motorrijtuigenbelasting" veh26 g).isEmpty then ["5200 Motorrijtuigenbelasting: a vehicle no rule reaches: LPG cars (art. 23 lid 2 b or 3 by installation type), bestelauto, motorrijwiel, vrachtauto, autobus (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.fuel == .diesel && 2009 ≤ v.firstRegYear) then ["5200 Motorrijtuigenbelasting: a diesel car first admitted from 2009 is taken as emitting at most 5 mg/km of particulates (no fijnstoftoeslag, art. 23 lid 4); 2009 is read as from 1 September"] else [])
  ++ (if g.vehicles.any (fun v => v.fuel == .hybrid || v.fuel == .pluginHybrid) then ["5200 Motorrijtuigenbelasting: a hybrid is taken as petrol-electric (no brandstoftoeslag, art. 23 lid 2)"] else [])
  -- Provinciewet art.222; the 2026 authority tables include provincial opcenten.
  -- Belastingdienst motorrijtuigenbelasting-tarieven.js, fetched 2026-11-27,
  -- SHA256 b3f1f517623242ac0779b890b386c5c5cbb4111d222dcb615cf97647df64db5d.
  -- Covered provinces: NH Noord-Holland, OV Overijssel, FL Flevoland, UT Utrecht,
  -- ZL Zeeland, LB Limburg, NB Noord-Brabant, DR Drenthe, FR Friesland,
  -- GR Groningen, GL Gelderland, ZH Zuid-Holland; province is an input.
  ++ (if g.vehicles.any (fun v => !(NlGlobal.Y2026.MrbAuthority.rules.any
        (fun t => t.computes g.year v))) then
        ["5200 Motorrijtuigenbelasting: provincial opcenten not modelled for vehicles outside the complete 2026 authority-table rules (Provinciewet art. 222, grade C)"] else [])
  ++ (if !g.vehicles.isEmpty then
        ["5200 Motorrijtuigenbelasting 2026: the input mass is read as the eigen massa (from 1 July 2026 the act reads massa rijklaar = eigen massa + 100 kg, bands moved by 100 kg: same tax)"] else [])
  ++ ["6000 Other taxes (6000): not modelled (grade C: gap pass 2, OECD Revenue Statistics book revenue under 6000)"]
  ++ NlGlobal.Other.bpmNotes bpmVeh26 g

-- 2026 values (cents per year, then euros through the rule) and the same cases through the 2025 definitions
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (p10nlYear base26).amount 1320 == 53328
#guard (p10nlYear p10nlBase).amount 1320 == 51820
#guard (p10nlYear base26).amount 550 == 8584
#guard (p10nlYear base26).amount 551 == 11648
#guard (p10nlYear base26).amount 3400 == 194448
#guard (p10nlYear diesel26).amount 1320 == 87712
#guard (p10nlYear other26).amount 1320 == 97984
#guard (p10nlYear gas26).amount 1320 == 38100
#guard (p10nlYear gas26).amount 800 == 0
#guard (veh26[1]!).amount 2026 { kind := "car", massKg := 1320, fuel := .petrol, firstRegYear := 2021 } == 533
#guard (p10nlVeh[2]!).amount 2025 { kind := "car", massKg := 1320, fuel := .petrol, firstRegYear := 2021 } == 518
#guard (veh26[3]!).amount 2026 { kind := "car", massKg := 1320, fuel := .diesel, firstRegYear := 2015 } == 1410
#guard (p10nlVeh[4]!).amount 2025 { kind := "car", massKg := 1320, fuel := .diesel, firstRegYear := 2015 } == 1370
#guard (veh26[0]!).amount 2026 { kind := "car", massKg := 1800, fuel := .electric, firstRegYear := 2023 } == 615
#guard (p10nlVeh[0]!).amount 2025 { kind := "car", massKg := 1800, fuel := .electric, firstRegYear := 2023 } == 213
-- plug-in hybrid, CO2 30 g/km: full tax in 2026 (art. 23b no longer reaches it), three quarters in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((veh26.filter (·.selects 2026 { kind := "car", massKg := 1320, fuel := .pluginHybrid, co2GKm := 30, firstRegYear := 2022 })).head!).multiplierBp == 100
#guard ((p10nlVeh.filter (·.selects 2025 { kind := "car", massKg := 1320, fuel := .pluginHybrid, co2GKm := 30, firstRegYear := 2022 })).head!).multiplierBp == 75

-- builder 5: BPM 2026 and the year boundary (100 g/km: 2 484 in 2025, 2 727 in 2026; diesel 70 g/km: no surcharge in
-- 2025, 114 in 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (bpmVeh26[0]!).amount 2026 { kind := "car", co2GKm := 0, fuel := .electric, firstRegYear := 2026, newReg := true } == 687
#guard (bpmVeh26[0]!).amount 2026 { kind := "car", co2GKm := 100, fuel := .petrol, firstRegYear := 2026, newReg := true } == 2727
#guard (bpmVeh26[0]!).amount 2026 { kind := "car", co2GKm := 160, fuel := .petrol, firstRegYear := 2026, newReg := true } == 14538 + 594 * 5
#guard (bpmVeh26[1]!).amount 2026 { kind := "car", co2GKm := 100, fuel := .diesel, firstRegYear := 2026, newReg := true } == 2727 + 3559
#guard (bpmVeh26[1]!).amount 2026 { kind := "car", co2GKm := 70, fuel := .diesel, firstRegYear := 2026, newReg := true } == 687 + 2 * 70 + 114
#guard (NlGlobal.Other.bpmVeh25[0]!).amount 2025 { kind := "car", co2GKm := 100, fuel := .petrol, firstRegYear := 2025, newReg := true } == 2484
#guard (bpmVeh26.filter (·.selects 2026 { kind := "car", co2GKm := 100, fuel := .petrol, firstRegYear := 2025, newReg := true })).isEmpty

end NlGlobal.Y2026.Other
