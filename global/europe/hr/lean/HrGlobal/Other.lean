import HrGlobal.Pit
import TaxKernel.Global2

/-!
# HR 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes (none recorded by the registry): tried registry row: no other notable tax; no provision read; would unlock: a statement in the statute or the tax authority's list of taxes for 2025

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: minor: no other national tax recorded by the registry; to confirm against the country's list of taxes


## 5200 Porez na cestovna motorna vozila (pass 11, kernel 2.4.0, grade B)
Source: Zakon o lokalnim porezima, pročišćeni tekst (NN 115/16 to 152/24), zakon.hr via the Internet Archive 2025-06-15 (`hr/law/zlp_zakonhr_wb20250615.txt`); NN 115/2016 (`hr/law/nn2016_115_2524_zlp.txt`).
* čl. 11 st. 1: owners of passenger cars, motorcycles and quadricycles pay the tax once a year, on registration or extension of the registration
* čl. 11 st. 3 t. 1 (cars, EUR): up to 55 kW 40 / 33 / 27; 55-70 kW 53 / 46 / 33; 70-100 kW 80 / 66 / 53; 100-130 kW 119 / 93 / 80; above 130 kW 199 / 159 / 133, for up to 2, 2 to 5 and 5 to 10 years of age; the table has no row for older vehicles
* čl. 12 st. 3: a vehicle acquired during the year and not registered before pays the annual tax less the part of the year before the purchase (the model prorates by months held)
* grade B: the euro amounts (NN 114/22) are read in an unofficial consolidated text; the 2016 Narodne novine text (kuna) agrees in structure

* **6000 not levied (cited, gap pass, grade B)**: European Commission TEDB, HR: list of the taxes in force on 1.7.2025 (types other direct and other indirect; taxIds 3181, 3201-3213, 3221, 3222) read against the OECD Revenue Statistics Interpretative Guide (Revenue Statistics 2021 edition, Internet Archive 2022-12-15, `tools/in_gap/oecd_interpretative_guide_wb20221215.pdf`) § 85 (6000: taxes on bases other than those of headings 1000-5000): none of the taxes the TEDB lists for 2025 is levied on a base outside headings 1000-5000: real estate transfer tax 4400; taxes and fees on games of chance and winnings 5126 / 5200 (§§ 14, 72); tax on road motor vehicles 5200; special tax on coffee and soft drinks 5128; special tax on motor vehicles 5200 (§ 83) (TEDB searches for the situation on 1.7.2025 (held as `tools/in_gap/tedb/search_*`))
-/

namespace HrGlobal.Other
open TaxKernel TaxKernel.Global

/-- guards: the amount of the first tax of `ts` that computes vehicle `v` in 2025 (-1: none computes it) -/
def p11amt (ts : List VehicleTax) (v : Vehicle) : Int :=
  match ts.find? (·.computes 2025 v) with
  | some t => t.amount 2025 v
  | none => -1

def p11hrCar (a b c d e : Int) : QtyTable := QtyTable.ofCeilings [(55, a), (70, b), (100, c), (130, d)] e
def p11hrMoto (a b c d : Int) : QtyTable := QtyTable.ofCeilings [(20, a), (50, b), (80, c)] d
def p11hrPcmv : String := "Porez na cestovna motorna vozila"
def p11hrRow (k : String) (lo hi : Int) (t : QtyTable) (st : String) : VehicleTax :=
  { name := p11hrPcmv, kinds := [k], «when» := [(.age, lo, hi)], parts := [(.engineKw, t)], level := .local, statute := st }
def p11hrVeh : List VehicleTax :=
  [{ name := p11hrPcmv, kinds := ["car", "motorcycle"], «when» := [(.age, 10, VehicleTax.noBound)], level := .local,    statute := "Zakon o lokalnim porezima čl. 11 st. 3: the tables stop at 10 years of age: older cars and motorcycles pay none" },  p11hrRow "car" (-1) 2 (p11hrCar 40 53 80 119 199) "Zakon o lokalnim porezima čl. 11 st. 3 t. 1: osobni automobili up to 2 years of age, EUR by kW",  p11hrRow "car" 2 5 (p11hrCar 33 46 66 93 159) "Zakon o lokalnim porezima čl. 11 st. 3 t. 1: osobni automobili 2 to 5 years of age, EUR by kW",  p11hrRow "car" 5 10 (p11hrCar 27 33 53 80 133) "Zakon o lokalnim porezima čl. 11 st. 3 t. 1: osobni automobili 5 to 10 years of age, EUR by kW",  p11hrRow "motorcycle" (-1) 2 (p11hrMoto 13 27 66 159) "Zakon o lokalnim porezima čl. 11 st. 3 t. 2: motocikli up to 2 years of age",  p11hrRow "motorcycle" 2 5 (p11hrMoto 11 20 53 133) "Zakon o lokalnim porezima čl. 11 st. 3 t. 2: motocikli 2 to 5 years of age",  p11hrRow "motorcycle" 5 10 (p11hrMoto 7 13 40 106) "Zakon o lokalnim porezima čl. 11 st. 3 t. 2: motocikli 5 to 10 years of age"]

/-! 2025 fix (builder 5, research c2025/hr.json entry 7, B): posebni porez na motorna vozila (Zakon o posebnom porezu
na motorna vozila, NN 15/13 ... 121/19; croatia-law zakon/2013/241 HEAD, version date not stated), new cars (kind "car",
first registered in the tax year): čl. 12 st. 1 the % of Tablica 1 by the selling price (čl. 10 st. 2 'prodajna cijena')
plus the % of Tablica 2 (diesel below EURO VI) or Tablica 3 (petrol, LPG, natural gas, EURO VI diesel) by CO2 g/km, both
of the whole price; st. 2 no CO2 part up to 85 / 90 g/km; čl. 5 st. 2 battery-electric vehicles not taxed. Kuna bands
at 7,53450 HRK/EUR (Zakon o uvođenju eura), rounded down to whole euros (exact for whole-euro prices). Euro 6 read as
EURO VI; hybrids read as petrol (B). Not modelled (C): used vehicles (market value), plug-in hybrids (st. 5), campers
(st. 6), motorcycles (čl. 13), godišnja naknada za uporabu javnih cesta. -/
def ppmvName : String := "Posebni porez na motorna vozila"
def ppmvKn (k : Int) : Int := k * 100000 / 753450
/-- Tablica 1: `(upper bound in kn, % x 10)` (-1: open) -/
def ppmvT1 : List (Int × Int) :=
  [(100000, 10), (150000, 20), (200000, 40), (250000, 60), (300000, 70), (350000, 80), (400000, 90), (450000, 110), (500000, 120), (-1, 140)]
/-- Tablica 2 (diesel): `(upper g/km, % x 10)`; the first row is the st. 2 zero band -/
def ppmvT2 : List (Int × Int) :=
  [(85, 0), (100, 15), (110, 25), (120, 35), (130, 70), (140, 115), (160, 160), (180, 180), (200, 200), (225, 230), (250, 270), (300, 290), (-1, 310)]
/-- Tablica 3 (petrol, LPG, natural gas, EURO VI diesel) -/
def ppmvT3 : List (Int × Int) :=
  [(90, 0), (100, 10), (110, 20), (120, 30), (130, 60), (140, 100), (160, 140), (180, 160), (200, 180), (225, 210), (250, 230), (300, 270), (-1, 290)]
/-- consecutive `(lo, hi, rate)` (`lo < x ≤ hi`) from the upper bounds; the first from 0 -/
def ppmvBands (t : List (Int × Int)) : List (Int × Int × Int) :=
  (t.foldl (fun (acc : List (Int × Int × Int) × Int) (p : Int × Int) => (acc.1 ++ [(acc.2, p.1, p.2)], p.1)) ([], -1)).1
def ppmvPrice : List (Int × Int × Int) :=
  (ppmvBands ppmvT1).map fun (lo, hi, r) => (if lo < 0 then lo else ppmvKn lo, if hi < 0 then hi else ppmvKn hi, r)
def ppmvPct (r : Int) : String := s!"{r / 10},{r % 10}"
def ppmvRule (fuels : List VehicleFuel) (eu : List (VehicleAttr × Int × Int)) (tab : String) (p c : Int × Int × Int) : VehicleTax :=
  { name := ppmvName, occasion := .registration, kinds := ["car"], fuels := fuels, proRata := false,
    «when» := [(.age, -1, 0), (.listPrice, p.1, p.2.1), (.co2GKm, c.1, c.2.1)] ++ eu,
    parts := [(.listPrice, { steps := [(0, p.2.2 + c.2.2)], den := 1000 })],
    statute := s!"Zakon o posebnom porezu na motorna vozila čl. 12 st. 1: Tablica 1 {ppmvPct p.2.2} % + {tab} {ppmvPct c.2.2} % of the selling price (čl. 10 st. 2; kuna bands at 7,53450)" }
def ppmvTab (fuels : List VehicleFuel) (eu : List (VehicleAttr × Int × Int)) (tab : String) (t : List (Int × Int)) : List VehicleTax :=
  ppmvPrice.flatMap fun p => (ppmvBands t).map fun c => ppmvRule fuels eu tab p c
/-! Fix 2 Dec 2026 (model review, X-a8b8365e): the percentages of Tablica 1-3 above are those of the 2013 text and are no longer
the law. Zakon o posebnom porezu na motorna vozila čl. 12 with the Uredba o načinu izračuna i visinama sastavnica za
izračun posebnog poreza na motorna vozila (NN 156/2022, in force 1.1.2023,
narodne-novine.nn.hr/clanci/sluzbeni/2022_12_156_2525.html) čl. 2 st. 3: for a car first registered from 1.1.2021 (WLTP)
PP = (VN + PC) + (ON + EN). Tablica 4 by the selling price: nil to 26.544,56; from 26.544,57 VN 398,17 + 3 %; 33.180,71
597,25 + 5 %; 39.816,85 929,06 + 7 %; 46.452,99 1.393,59 + 9 %; 53.089,13 1.990,84 + 11 %; 59.725,27 2.720,82 + 13 %;
66.361,41 3.583,51 + 15 %; 72.997,55 4.578,93 + 16 %; 79.633,70 5.640,71 + 17 % (each % of the price above the lower
limit of the group; every VN is the sum of the groups below, so the table is the marginal scale below with the 398,17
entering at 26.545). Tablica 5 (diesel) by CO2 g/km: 95 ON 11,28 + 13,94 per g; 125 429,48 + 24,55; 155 1.165,98 + 146,00;
190 6.275,98 + 165,90; 215 10.423,48 + 179,18; 255 17.590,68 + 205,72. Tablica 6 (petrol, LPG, natural gas, other fuels
but diesel): 95 ON 3,32 + 5,97; 125 182,42 + 18,58; 155 739,82 + 73,66; 175 2.213,02 + 96,22; 200 4.618,52 + 129,40;
240 9.794,52 + 218,99 (below 95 g/km no CO2 part; each ON is the sum of the groups below). No Euro class distinction for
diesel any more. Whole-euro price and whole g/km; each part rounded down to the euro. -/
def ppmvPriceT4 : QtyTable :=
  { steps := [(26544, 39817), (26545, 3), (33181, 5), (39817, 7), (46453, 9), (53089, 11), (59725, 13), (66361, 15), (72998, 16), (79634, 17)], den := 100 }
def ppmvCo2T5 : QtyTable :=
  { steps := [(94, 1128), (95, 1394), (125, 2455), (155, 14600), (190, 16590), (215, 17918), (255, 20572)], den := 100 }
def ppmvCo2T6 : QtyTable :=
  { steps := [(94, 332), (95, 597), (125, 1858), (155, 7366), (175, 9622), (200, 12940), (240, 21899)], den := 100 }
def ppmvRule2 (fuels : List VehicleFuel) (tab : String) (co2 : QtyTable) : VehicleTax :=
  { name := ppmvName, occasion := .registration, kinds := ["car"], fuels := fuels, proRata := false,
    «when» := [(.age, -1, 0)],
    parts := [(.listPrice, ppmvPriceT4), (.co2GKm, co2)],
    statute := s!"Zakon o posebnom porezu na motorna vozila čl. 12; Uredba NN 156/2022 čl. 2 st. 3: PP = (VN + PC) + (ON + EN), Tablica 4 by the selling price and {tab} by CO2 g/km" }
def ppmvVeh : List VehicleTax :=
  [{ name := ppmvName, occasion := .registration, kinds := ["car"], fuels := [.electric], proRata := false, «when» := [(.age, -1, 0)],
     statute := "Zakon o posebnom porezu na motorna vozila čl. 5 st. 2: vehicles driven only by electricity are not taxed" }]
  ++ [ppmvRule2 [.petrol, .lpg, .cng, .hybrid] "Tablica 6 (benzin, UNP, prirodni plin i druga goriva osim dizelskog)" ppmvCo2T6,
      ppmvRule2 [.diesel] "Tablica 5 (dizelsko gorivo)" ppmvCo2T5]
def ppmvFamily : Family :=
  { name := "5200 Posebni porez na motorna vozila", covers := [.useOfGoods], run := fun _ g _ => vehicleTaxCharges ppmvVeh g (firstOnly := true) }
def ppmvNotes (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown ppmvName ppmvVeh g).isEmpty then ["5200 posebni porez na motorna vozila: a new car lacks the price, CO2 or (diesel) Euro class (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.newReg && (v.firstRegYear != g.year || v.kind != "car" || v.fuel == .pluginHybrid)) then ["5200 posebni porez na motorna vozila: used vehicles (market value), plug-in hybrids, campers and motorcycles not modelled (grade C)"] else [])

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5200 Porez na cestovna motorna vozila (pass 11)", covers := [.useOfGoods],
     run := fun args g prev =>
       vehicleTaxCharges p11hrVeh g (firstOnly := true) }, ppmvFamily]

def absent : List Absent :=
  [{ oecd := .other, why := "none of the taxes the TEDB lists for 2025 is levied on a base outside headings 1000-5000: real estate transfer tax 4400; taxes and fees on games of chance and winnings 5126 / 5200 (§§ 14, 72); tax on road motor vehicles 5200; special tax on coffee and soft drinks 5128; special tax on motor vehicles 5200 (§ 83)" }]

def notes : List String := ["HR 5200 Porez na cestovna motorna vozila pass 11: consolidated text in force from 1 January 2024 (zakon.hr via the Internet Archive 2025-06-15, `hr/law/zlp_zakonhr_wb20250615.txt`); original NN 115/2016 (`hr/law/nn2016_115_2524_zlp.txt`) (grade B)", "HR 6000 gap pass: not levied (cited, B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  ppmvNotes g ++
  (if !(vehicleTaxUnknown "Porez na cestovna motorna vozila" p11hrVeh g).isEmpty then ["5200 Porez na cestovna motorna vozila: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if !(vehicleTaxUnmatched "Porez na cestovna motorna vozila" p11hrVeh g).isEmpty then ["5200 Porez na cestovna motorna vozila: a vehicle no rule reaches: quadricycles, vehicles other than cars and motorcycles (grade C)"] else [])
  ++ (if !g.vehicles.isEmpty then ["5200 porez na cestovna motorna vozila: the age is read in calendar years since first registration (2 / 5 / 10-year boundaries fall in the lower column)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p11amt p11hrVeh { kind := "car", fuel := .petrol, engineKw := 85, firstRegYear := 2021 } == 66
#guard p11amt p11hrVeh { kind := "car", fuel := .petrol, engineKw := 55, firstRegYear := 2024 } == 40
#guard p11amt p11hrVeh { kind := "car", fuel := .petrol, engineKw := 56, firstRegYear := 2023 } == 53
#guard p11amt p11hrVeh { kind := "car", fuel := .petrol, engineKw := 140, firstRegYear := 2018 } == 133
#guard p11amt p11hrVeh { kind := "car", fuel := .petrol, engineKw := 140, firstRegYear := 2014 } == 0
#guard p11amt p11hrVeh { kind := "motorcycle", fuel := .petrol, engineKw := 60, firstRegYear := 2022 } == 53

-- 2025 fix guards (builder 5): new cars registered in 2025 (EUR; kuna bands converted at 7,53450)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ppmvPrice.take 2 == [(-1, 13272, 10), (13272, 19908, 20)]
#guard ppmvVeh.length == 3
-- X-a8b8365e: petrol, 30,000 EUR, 91 g/km: 398,17 + 3 % x 3.455 = 501,82, no CO2 part
#guard p11amt ppmvVeh { kind := "car", fuel := .petrol, listPrice := 30000, co2GKm := 91, firstRegYear := 2025, newReg := true } == 501
#guard p11amt ppmvVeh { kind := "car", fuel := .petrol, listPrice := 20000, co2GKm := 125, firstRegYear := 2025, newReg := true } == 182
#guard p11amt ppmvVeh { kind := "car", fuel := .petrol, listPrice := 13200, co2GKm := 90, firstRegYear := 2025, newReg := true } == 0
#guard p11amt ppmvVeh { kind := "car", fuel := .diesel, euroClass := 5, listPrice := 30000, co2GKm := 150, firstRegYear := 2025, newReg := true } == 1544
#guard p11amt ppmvVeh { kind := "car", fuel := .diesel, euroClass := 6, listPrice := 30000, co2GKm := 150, firstRegYear := 2025, newReg := true } == 1544
#guard p11amt ppmvVeh { kind := "car", fuel := .petrol, listPrice := 80000, co2GKm := 310, firstRegYear := 2025, newReg := true } == 30825
#guard p11amt ppmvVeh { kind := "car", fuel := .electric, listPrice := 40000, firstRegYear := 2025, newReg := true } == 0
#guard p11amt ppmvVeh { kind := "car", fuel := .petrol, listPrice := 20000, co2GKm := 125, firstRegYear := 2020 } == -1

end HrGlobal.Other
