import ChGlobal.Place
import ChGlobal.Pit
import TaxKernel.Global2

/-!
# CH 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes recorded by the registry (Kirchensteuer (ZH); Personalsteuer (ZH CHF 24)): tried the registry's row (background, not a read text); not modelled; would unlock: the statutes named in the registry row

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: model (small): Kirchensteuer ZH (multiplier of the cantonal simple tax) and Personalsteuer CHF 24


## 5200 Verkehrsabgabe (Kanton Zürich) (pass 13, kernel 2.5.0, grade B)
Source: Kanton Zürich, Strassenverkehrsamt, "Verkehrsabgabe für Auto & Kleinbus" (official guide; the VAG and VAV texts were not read).
* the yearly tax on cars, minibuses and light motor vehicles up to 3,5 t is the sum of an amount for the cylinder capacity (field 37) and one for the total weight (field 33)
* cylinder capacity: up to 1 200 cm3 CHF 69; then 88, 108, 128, 148 for each further 200 cm3 to 2 000; 2 001-2 500 CHF 208; then +150 per 500 cm3 to 6 000 (1 258); then +300 per 1 000 cm3 to 11 000 (2 758); +300 per further started 1 000 cm3
* total weight: up to 1 200 kg CHF 50; 70, 100, 130, 160, 190 for each further 200 kg to 2 200; then 310, 430, 550, 670, 790 to 3 200 kg; 3 201-3 500 kg CHF 930
* rebate: 80 % (efficiency category A) or 50 % (B) with at most 130 g CO2/km, in the year of first registration and the three following years (the category is not an input: not applied)
* Hand check (case ch-veh): petrol car of 1 984 cm3 and 1 950 kg total weight: 148 + 160 = CHF 308


## 6000 Personalsteuer (Stadt Zürich) and Kirchensteuer (ZH) (gap pass, grade C)
Source: Steuergesetz des Kantons Zürich (LS 631.1, Nachtrag 127, `ch/law/stgzh_127.txt`) §§ 199-201.
* § 199 (1): the political municipalities levy a Personalsteuer on the taxable natural persons resident in their area; (2) spouses each owe it in full; (3) from the year of majority
* § 200: the Personalsteuer is Fr. 24. Computed inside the 1.x line (ChTax.Basic: + Personalsteuer 24 per adult); no second charge; OECD heading 6000 (guide § 85: taxes on individuals in the form of a poll tax)
* § 201 (1): the parishes (Kirchgemeinden) of the cantonal church corporations may levy taxes under this act: OECD Revenue Statistics Interpretative Guide (Revenue Statistics 2021 edition, Internet Archive 2022-12-15, `tools/in_gap/oecd_interpretative_guide_wb20221215.pdf`) § 6: church taxes are included only in countries where the church forms part of general government; levies paid to non-government bodies are excluded even where compulsory, unless the government is more than an agent
-/

namespace ChGlobal.Other
open TaxKernel TaxKernel.Global

/-- guards: the amount of the first tax of `ts` that computes vehicle `v` in 2025 (-1: none computes it) -/
def p11amt (ts : List VehicleTax) (v : Vehicle) : Int :=
  match ts.find? (·.computes 2025 v) with
  | some t => t.amount 2025 v
  | none => -1

/-- Kanton Zürich, Verkehrsabgabe für Auto & Kleinbus (VAG LS 741.1, VAV LS 741.11; Strassenverkehrsamt tariff 2025) -/
def p13chZhCcm : QtyTable := QtyTable.ofCeilings [(1200, 69), (1400, 88), (1600, 108), (1800, 128), (2000, 148), (2500, 208), (3000, 358), (3500, 508), (4000, 658), (4500, 808), (5000, 958), (5500, 1108), (6000, 1258), (7000, 1558), (8000, 1858), (9000, 2158), (10000, 2458)] 2758
def p13chZhKg : QtyTable := QtyTable.ofCeilings [(1200, 50), (1400, 70), (1600, 100), (1800, 130), (2000, 160), (2200, 190), (2400, 310), (2600, 430), (2800, 550), (3000, 670), (3200, 790)] 930
def p13chZhVeh : List VehicleTax :=
  [ { name := "Verkehrsabgabe (Kanton Zürich)", kinds := [.car], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other],     when := [(.engineCcm, -1, 11000), (.massKg, -1, 3500)], parts := [(.engineCcm, p13chZhCcm), (.massKg, p13chZhKg)], level := .local,     statute := "Verkehrsabgabengesetz ZH (LS 741.1), Verkehrsabgabenverordnung (LS 741.11): Hubraum + Gesamtgewicht" } ]

/-- Cantone Ticino, Imposta di circolazione per automobili (LITC, RL 760.300; formula del Gran Consiglio
11.12.2023, in vigore dal 01.01.2024, applies 2024-2026; verified on
https://www4.ti.ch/di/sc/veicoli/imposta-di-circolazione/calcolo-imposta/imposta-automobile):
«((massa a vuoto x 0.1) + (kW x coefficiente CO2 Kv)) x coefficiente cantonale K» with K = 1.
Kv: Benzina 2.4, Benzina/Elettrico 1.4, Diesel 2.5, Diesel/Elettrico 1.9 (not separately distinguished in
canonical VehicleFuel; .hybrid / .pluginHybrid use petrol-hybrid Kv 1.4), Elettrico 0.2, LPG 2.0, CNG 1.9,
Idrogeno 0.7, Altri carburanti 2.7. Input massKg is read as massa a vuoto for TI vehicles.
Each Kv is stored as 10*Kv and scaled by multiplierBp := 1000 (x 0.1), rounded half-up to CHF 1. -/
def p13chTiRule (fuel : VehicleFuel) (kv10 : Int) : VehicleTax :=
  { name := "Imposta di circolazione (Cantone Ticino)",
    kinds := [.car],
    fuels := [fuel],
    region := "TI",
    when := [(.massKg, -1, -1), (.engineKw, -1, -1)],
    parts := [(.massKg, QtyTable.perUnit 1 1), (.engineKw, QtyTable.perUnit kv10 1)],
    multiplierBp := 1000,
    round := { mode := .halfUp },
    level := .local,
    statute := "Cantone Ticino, Legge sulle imposte e tasse di circolazione dei veicoli a motore (LITC, RL 760.300; formula del Gran Consiglio 11.12.2023, in vigore dal 2024): ((massa a vuoto × 0.1) + (kW × Kv)) × K (K = 1)" }

def p13chTiVeh : List VehicleTax :=
  [ p13chTiRule .petrol 24
  , p13chTiRule .diesel 25
  , p13chTiRule .electric 2
  , p13chTiRule .hybrid 14
  , p13chTiRule .pluginHybrid 14
  , p13chTiRule .lpg 20
  , p13chTiRule .cng 19
  , p13chTiRule .hydrogen 7
  , p13chTiRule .other 27 ]

/-- Canton du Valais (canton VS, cantonal tax), Loi sur l'imposition des véhicules automobiles du 16.12.2014, Art. 5 al. 1
ch. 1.1, official "Barème d'impôt dès le 01.01.2015" (vs.ch PDF, `ch/law/ch_vs_bareme_vehicules_20150101.pdf`, sha256
38d5aca7d8014d84e14daef703adf67fd4468dcdccf4a375c7e252685d169531, fetched 2026-12-13; in force since 1.1.2015, so the
same for 2025 and 2026): «véhicules automobiles destinés au transport de personnes jusqu'à 9 places au plus ... et au
transport de marchandises jusqu'à 3'500 kg de poids total - jusqu'à 1'000 cm3 de cylindrée SFr. 145.00 puis, supplément
de CHF 11.50 pour chaque tranche entière ou entamée de 100 cm3»; «de 1'301 cm3 à 1'400 cm3 SFr. 200.00»; «de 2'901 cm3
à 3'000 cm3 SFr. 400.00»; table printed to 5'600 cm3 SFr. 699.00 («etc.»). Amounts stored in Rappen, multiplierBp 100
gives CHF, rounded half-up to CHF 1. Conditions: car (modelled, kind), region VS (modelled), up to 5'600 cm3 (modelled;
above: not read), at most 9 seats and goods vehicles up to 3'500 kg total weight (not modelled: seats and total weight
are not tested; ch. 1.2 above 3'500 kg not modelled), electric cars (ch. other than 1.1, not read: not selected). -/
def p13chVsCcm : QtyTable := QtyTable.ofCeilings [(1000, 14500), (1100, 15650), (1200, 16800), (1300, 17950), (1400, 20000), (1500, 21150), (1600, 22300), (1700, 23450), (1800, 24600), (1900, 25750), (2000, 26900), (2100, 28050), (2200, 29200), (2300, 30350), (2400, 31500), (2500, 32650), (2600, 33800), (2700, 34950), (2800, 36100), (2900, 37250), (3000, 40000), (3100, 41150), (3200, 42300), (3300, 43450), (3400, 44600), (3500, 45750), (3600, 46900), (3700, 48050), (3800, 49200), (3900, 50350), (4000, 51500), (4100, 52650), (4200, 53800), (4300, 54950), (4400, 56100), (4500, 57250), (4600, 58400), (4700, 59550), (4800, 60700), (4900, 61850), (5000, 63000), (5100, 64150), (5200, 65300), (5300, 66450), (5400, 67600), (5500, 68750), (5600, 69900)] 69900
def p13chVsVeh : List VehicleTax :=
  [ { name := "Impôt sur les véhicules automobiles (Canton du Valais)", kinds := [.car],
      fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], region := "VS",
      when := [(.engineCcm, -1, 5600)], parts := [(.engineCcm, p13chVsCcm)], multiplierBp := 100,
      round := { mode := .halfUp }, level := .local,
      statute := "Canton du Valais, Loi sur l'imposition des véhicules automobiles du 16.12.2014, Art. 5 al. 1 ch. 1.1 (barème dès le 01.01.2015)" } ]

def p13chAllVeh : List VehicleTax := p13chTiVeh ++ p13chVsVeh ++ p13chZhVeh

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5200 Verkehrsabgabe (Kanton Zürich) (pass 13)", covers := [.useOfGoods],
     run := fun args g prev =>
       vehicleTaxCharges p13chAllVeh g (firstOnly := true) }]

def absent : List Absent :=
  []

def notes : List String := ["CH 5200 Verkehrsabgabe (Kanton Zürich) pass 13: zh.ch, Verkehrsabgabe für Auto & Kleinbus, via the Internet Archive 2025-04-27 (`ch/law/zh_verkehrsabgabe_auto_wb20250427.html`) (grade B)", "CH gap pass: Personalsteuer (Stadt Zürich); Kirchensteuer (ZH); Other taxes (6200: military-service exemption tax and other items)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  let nonTi := g.vehicles.any (fun v => ChGlobal.ChPlace.ofText v.region != ChGlobal.ChPlace.ti && ChGlobal.ChPlace.ofText v.region != ChGlobal.ChPlace.vs)
  (if !(vehicleTaxUnknown "Verkehrsabgabe (Kanton Zürich)" p13chAllVeh g).isEmpty then ["5200 Verkehrsabgabe / Imposta di circolazione: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if !(vehicleTaxUnmatched "Verkehrsabgabe (Kanton Zürich)" p13chAllVeh g).isEmpty then ["5200 Verkehrsabgabe (Kanton Zürich): a vehicle no rule reaches: electric and fuel-cell cars (their tariff was not read), cars above 3,5 t or 11 000 cm3, vans, motorcycles, lorries and trailers (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => ChGlobal.ChPlace.ofText v.region == ChGlobal.ChPlace.vs) then ["5200 impôt sur les véhicules (VS): seats (at most 9) and total weight (goods vehicles up to 3'500 kg) are not tested; ch. 1.2 and other categories not modelled"] else [])
  ++ (if nonTi then ["5200 Verkehrsabgabe (Zürich): the input's mass is read as the total weight (Gesamtgewicht, field 33); the canton is taken as Zürich for every vehicle outside TI and VS"] else [])
  ++ (if g.vehicles.any (fun v => ChGlobal.ChPlace.ofText v.region != ChGlobal.ChPlace.ti && ChGlobal.ChPlace.ofText v.region != ChGlobal.ChPlace.vs && decide (2022 ≤ v.firstRegYear)) then ["5200 Verkehrsabgabe (Zürich): the 80 % / 50 % rebate for efficiency categories A and B (at most 130 g/km) in the first four years is not applied: the category is not an input (grade C)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p11amt p13chZhVeh { kind := "car", fuel := .petrol, engineCcm := 1984, massKg := 1950, firstRegYear := 2019 } == 308
#guard p11amt p13chZhVeh { kind := "car", fuel := .petrol, engineCcm := 1200, massKg := 1200, firstRegYear := 2019 } == 119
#guard p11amt p13chZhVeh { kind := "car", fuel := .diesel, engineCcm := 1201, massKg := 1201, firstRegYear := 2019 } == 158
#guard p11amt p13chZhVeh { kind := "car", fuel := .petrol, engineCcm := 2998, massKg := 2400, firstRegYear := 2019 } == 668
#guard p11amt p13chZhVeh { kind := "car", fuel := .petrol, engineCcm := 10500, massKg := 3500, firstRegYear := 2019 } == 3688
#guard p11amt p13chZhVeh { kind := "car", fuel := .hybrid, engineCcm := 1798, massKg := 1800, firstRegYear := 2019 } == 258
#guard p11amt p13chZhVeh { kind := "car", fuel := .electric, massKg := 2100, firstRegYear := 2023 } == -1
#guard p11amt p13chZhVeh { kind := "car", fuel := .petrol, engineCcm := 1984, massKg := 3600, firstRegYear := 2019 } == -1
#guard p11amt p13chTiVeh { kind := "car", fuel := .diesel, engineKw := 100, massKg := 2600, region := "TI" } == 510
#guard p11amt p13chTiVeh { kind := "car", fuel := .petrol, engineKw := 100, massKg := 2600, region := "TI" } == 500
#guard p11amt p13chTiVeh { kind := "car", fuel := .diesel, engineKw := 100, massKg := 3000, region := "TI" } == 550
#guard p11amt p13chTiVeh { kind := "car", fuel := .electric, engineKw := 150, massKg := 3000, region := "TI" } == 330
#guard p11amt p13chTiVeh { kind := "car", fuel := .petrol, engineKw := 100, massKg := 3000, region := "TI" } == 540

-- provenance: official worked example: "Barème d'impôt dès le 01.01.2015" (Canton du Valais), https://www.vs.ch/documents/18119/658097/Bar%C3%AAme+d%27imp%C3%B4t+d%C3%A8s+le+01.01.2015.pdf/7107a82f-d992-4a84-ba34-2352a312e5b7
#guard p11amt p13chAllVeh { kind := "car", fuel := .petrol, engineCcm := 600, region := "VS" } == 145
-- provenance: statute (VS barème Art. 5 al. 1 ch. 1.1: 1001-1100 cm3 SFr. 156.50 half-up, 1301-1400 SFr. 200, 2901-3000 SFr. 400, 5501-5600 SFr. 699; above 5600 not read)
#guard p11amt p13chAllVeh { kind := "car", fuel := .petrol, engineCcm := 1001, region := "VS" } == 157
#guard p11amt p13chAllVeh { kind := "car", fuel := .diesel, engineCcm := 1350, region := "VS" } == 200
#guard p11amt p13chAllVeh { kind := "car", fuel := .petrol, engineCcm := 2950, region := "VS" } == 400
#guard p11amt p13chAllVeh { kind := "car", fuel := .petrol, engineCcm := 5600, region := "VS" } == 699
#guard p11amt p13chVsVeh { kind := "car", fuel := .petrol, engineCcm := 5601, region := "VS" } == -1

end ChGlobal.Other
