import EsGlobal.Place
import EsGlobal.Pit
import TaxKernel.Global2

/-!
# ES 2025 / 2026: Other taxes

## 5200 Impuesto especial sobre determinados medios de transporte (IEDMT, pass 10)
Source: Ley 38/1992 (LIIEE), BOE texto consolidado (`es/law/iedmt_ley38_1992.txt`); TRLRHL (RDLeg 2/2004) (`es/law/trlrhl.txt`).
* art. 69 a): base = VAT base of acquisition
* art. 70.1 epígrafe: a) CO2 ≤ 120 g/km, b) single non-combustion motor; 2.º 120–159; 3.º 160–199; 4.º ≥ 200
* art. 70.2 b) Península/Illes Balears rates: 0,00 / 4,75 / 9,75 / 14,75 %

## 5200 Impuesto sobre vehículos de tracción mecánica (IVTM, pass 10)
Sources:
* TRLRHL (RDLeg 2/2004) art. 95.1 A) turismos (held `es/law/trlrhl.txt`, line 1826):
  "De menos de ocho caballos fiscales 12,62 / De 8 hasta 11,99 … 34,08 / De 12 hasta 15,99 … 71,94 /
  De 16 hasta 19,99 … 89,61 / De 20 caballos fiscales en adelante 112,00"
* TRLRHL art. 95.4: "Los ayuntamientos podrán incrementar las cuotas … mediante la aplicación sobre ellas de
  un coeficiente, el cual no podrá ser superior a 2." (up to 2× per HP bracket)
* SUMA Gestión Tributaria (Diputación Provincial de Alicante) official IVTM calculator
  https://www.suma.es/cuerpo_calc_imp.xhtml (queried 2026-11-27), 15 Alicante-province municipalities.
  grid source.json SHA: 851766b0 (es_ft_rt1_suma_ivtm_2026_grid/source.json).
  All 15 rates are within [national tariff, 2 × national tariff] ✓ (art. 95.4).
  INE region codes: 03xxx = Alicante province.
  2025: same ordinances (no 2025 SUMA IVTM grid; the 2026 source is used for both keys — the ordinance
  amounts in SUMA are the 2026 enacted figures; without a 2025-specific official source, 2025 is modelled
  with the same amounts and stated as partially unread for 2025, grade B).
  Year in force: 2026 enacted ordinances (source.json version_date 2026-11-27).
  Statute: TRLRHL art. 95.1 (national tariff) × municipal coefficient (art. 95.4); ordinance amounts
  read from SUMA official calculator; each amount is the server-computed EUR × 100 cent value.
* TRLRHL art. 96.3: dated first acquisitions held through year-end use calendar quarters.
* Bonificaciones (art. 95.6) not modelled.
* Default for unknown municipalities: national tariff (art. 95.1, no coefficient).
-/

namespace EsGlobal.Other
open TaxKernel TaxKernel.Global

def p10esIedmtR (lo hi bp : Int) (st : String) : VehicleTax :=
  { name := "Impuesto especial sobre determinados medios de transporte", kinds := [.car], occasion := .registration, fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng], when := [(.co2GKm, lo, hi)], parts := [(.value, QtyTable.perUnit bp 10000)], statute := st }
/-- Ley 38/1992 art. 69 a), 70 (Península e Illes Balears, no autonomous rates): first definitive registration in Spain -/
def p10esIedmt : List VehicleTax :=
  [{ name := "Impuesto especial sobre determinados medios de transporte", kinds := [.car], occasion := .registration,    when := [(.co2GKm, -1, 120)], statute := "Ley 38/1992 art. 70.1 epígrafe 1.º a), 70.2 b): CO2 not above 120 g/km, 0 por 100" },  p10esIedmtR 120 159 475 "Ley 38/1992 art. 69 a), 70.1 epígrafe 2.º, 70.2 b): CO2 above 120 and below 160 g/km, 4,75 por 100",  p10esIedmtR 159 199 975 "Ley 38/1992 art. 69 a), 70.1 epígrafe 3.º, 70.2 b): CO2 from 160 to below 200 g/km, 9,75 por 100",  p10esIedmtR 199 1000000 1475 "Ley 38/1992 art. 69 a), 70.1 epígrafe 4.º a), 70.2 b): CO2 of 200 g/km or more, 14,75 por 100"]
/-- TRLRHL art. 95.1 A) turismos national tariff, cents, by caballos fiscales: <8, 8-11, 12-15, 16-19, ≥20 -/
def p10esIvtmT : QtyTable := QtyTable.ofCeilings [(7, 1262), (11, 3408), (15, 7194), (19, 8961)] 11200

/-- IVTM per-municipality tariff for Alicante-province municipalities (SUMA official calculator 2026).
    Amounts in cents; order: lt8, 8to11, 12to15, 16to19, ge20.
    Source: SUMA Gestión Tributaria https://www.suma.es/cuerpo_calc_imp.xhtml (queried 2026-11-27).
    TRLRHL art. 95.4: each is ≤ 2 × national tariff. -/
def sumaMunicipalIvtmTable (lt8 a8to11 a12to15 a16to19 ge20 : Int) : QtyTable :=
  QtyTable.ofCeilings [(7, lt8), (11, a8to11), (15, a12to15), (19, a16to19)] ge20

/-- One IVTM VehicleTax entry for a known Alicante municipality, using the SUMA amount table. -/
def ivtmForMunicipality (region name : String) (tbl : QtyTable) : VehicleTax :=
  { name := s!"Impuesto sobre vehículos de tracción mecánica ({name})",
    kinds := [.car], region := region,
    parts := [(.fiscalHp, tbl)],
    multiplierBp := 100, level := .local,
    statute := s!"TRLRHL arts. 95.1, 95.4; SUMA Gestión Tributaria 2026 (Alicante prov.): {name} official ordinance amounts" }

/-- IVTM municipal amounts: 15 Alicante-province municipalities (SUMA official calculator 2026).
    Amounts are exact server-computed EUR×100 cent values per HP bracket.
    Source: https://www.suma.es/cuerpo_calc_imp.xhtml (queried 2026-11-27); grid source.json SHA 851766b0.
    All within [national, 2× national] per TRLRHL art. 95.4. -/
def p10esIvtmAlicante : List VehicleTax :=
  [-- INE 03018 ALTEA: 20.19 / 57.33 / 115.10 / 143.38 / 179.20 EUR
   ivtmForMunicipality "03018" "ALTEA" (sumaMunicipalIvtmTable 2019 5733 11510 14338 17920),
   -- INE 03019 ASPE: 18.20 / 57.33 / 121.94 / 159.25 / 200.20 EUR
   ivtmForMunicipality "03019" "ASPE" (sumaMunicipalIvtmTable 1820 5733 12194 15925 20020),
   -- INE 03031 BENIDORM: 16.41 / 44.30 / 93.52 / 143.38 / 179.20 EUR
   ivtmForMunicipality "03031" "BENIDORM" (sumaMunicipalIvtmTable 1641 4430 9352 14338 17920),
   -- INE 03047 CALP: 22.72 / 61.34 / 129.49 / 161.30 / 201.60 EUR
   ivtmForMunicipality "03047" "CALP" (sumaMunicipalIvtmTable 2272 6134 12949 16130 20160),
   -- INE 03050 EL CAMPELLO: 20.95 / 56.91 / 122.30 / 158.61 / 196.00 EUR
   ivtmForMunicipality "03050" "EL CAMPELLO" (sumaMunicipalIvtmTable 2095 5691 12230 15861 19600),
   -- INE 03059 CREVILLENT: 24.45 / 66.65 / 138.90 / 173.20 / 217.35 EUR
   ivtmForMunicipality "03059" "CREVILLENT" (sumaMunicipalIvtmTable 2445 6665 13890 17320 21735),
   -- Elx IVTM art. 2.1(a), BOP 241 (19.12.2023), from 1.1.2024: «De 20 caballos fiscales en adelante ... 208,28».
   ivtmForMunicipality "03065" "ELX" (sumaMunicipalIvtmTable 2344 6336 13380 16664 20828),
   -- INE 03066 ELDA: 24.70 / 66.70 / 140.81 / 175.39 / 219.21 EUR
   ivtmForMunicipality "03066" "ELDA" (sumaMunicipalIvtmTable 2470 6670 14081 17539 21921),
   -- INE 03099 ORIHUELA: 18.05 / 50.00 / 106.20 / 136.70 / 163.80 EUR
   ivtmForMunicipality "03099" "ORIHUELA" (sumaMunicipalIvtmTable 1805 5000 10620 13670 16380),
   -- INE 03104 PETRER: 24.95 / 67.38 / 142.24 / 177.17 / 221.44 EUR
   ivtmForMunicipality "03104" "PETRER" (sumaMunicipalIvtmTable 2495 6738 14224 17717 22144),
   -- INE 03121 SANTA POLA: 24.11 / 65.10 / 137.39 / 171.16 / 213.95 EUR
   ivtmForMunicipality "03121" "SANTA POLA" (sumaMunicipalIvtmTable 2411 6510 13739 17116 21395),
   -- INE 03122 SANT VICENT DEL RASPEIG: 25.24 / 67.82 / 143.16 / 178.32 / 224.00 EUR
   ivtmForMunicipality "03122" "SANT VICENT DEL RASPEIG" (sumaMunicipalIvtmTable 2524 6782 14316 17832 22400),
   -- INE 03133 TORREVIEJA: 22.72 / 61.34 / 129.49 / 161.30 / 201.60 EUR
   ivtmForMunicipality "03133" "TORREVIEJA" (sumaMunicipalIvtmTable 2272 6134 12949 16130 20160),
   -- INE 03139 LA VILA JOIOSA: 17.67 / 47.71 / 100.72 / 125.45 / 156.80 EUR
   ivtmForMunicipality "03139" "LA VILA JOIOSA" (sumaMunicipalIvtmTable 1767 4771 10072 12545 15680),
   -- INE 03140 VILLENA: 21.68 / 59.87 / 131.78 / 179.22 / 224.00 EUR
   ivtmForMunicipality "03140" "VILLENA" (sumaMunicipalIvtmTable 2168 5987 13178 17922 22400)]

/-- National IVTM (default for municipalities without a known coefficient). -/
def p10esIvtm : List VehicleTax :=
  [{ name := "Impuesto sobre vehículos de tracción mecánica", kinds := [.car], parts := [(.fiscalHp, p10esIvtmT)],    multiplierBp := 100, level := .local,    statute := "TRLRHL (RDLeg. 2/2004) art. 95.1 A): cuadro de tarifas, turismos (without a municipal coefficient, art. 95.4)" }]

/-- Combined IVTM list: Alicante municipalities first (matched by region), then national default.
    A car with region 03065 takes the Elx entry before the national fallback. -/
def p10esIvtmAll : List VehicleTax := p10esIvtmAlicante ++ p10esIvtm

def firstAcquisitionQuarters? (year : Nat) (vehicle : Vehicle) : Option Nat := do
  guard (vehicle.newReg && vehicle.firstRegYear == year)
  let (fromYear, month, day) ← vehicle.heldFrom.ymd?
  guard (fromYear == year && month == vehicle.firstRegMonth && day == vehicle.firstRegDay)
  guard (vehicle.heldTo.ymd? == some (year, 12, 31))
  return 4 - (month - 1) / 3 -- TRLRHL art. 96.1–3: «por trimestres naturales en los casos de primera adquisición».

def ivtmCharges (g : CanonGlobal) : List Charge :=
  g.vehicles.zipIdx.filterMap fun (vehicle, index) => do
    let rule ← p10esIvtmAll.find? (·.computesIn g vehicle)
    let ordinary := rule.toChargeIn g vehicle index
    if g.year != 2025 && g.year != 2026 then return ordinary
    let quarters := if !vehicle.newReg && vehicle.months == 12 && EsGlobal.EsMunicipality.ofText vehicle.region == EsGlobal.EsMunicipality.elx then some 4
                    else firstAcquisitionQuarters? g.year vehicle
    let some count := quarters | return ordinary
    let cents := divR .halfUp (rule.basic g.year vehicle * (count : Int)) 4
    let ordinance := if EsGlobal.EsMunicipality.ofText vehicle.region == EsGlobal.EsMunicipality.elx then "Ordenanza IVTM Elx art. 2.1(a), BOP 241 de 19.12.2023" else rule.statute
    let base := rule.shownBase g.year vehicle
    return charge rule.oecd rule.name base.1 (fun _ => base.2) (fun _ => divR .down cents 100)
      (event := ordinary.event) (level := rule.level)
      (statute := s!"{ordinance}; TRLRHL art. 96; {count}/4 trimestres naturales; cuota (céntimos): {cents}")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5200 Impuesto especial sobre determinados medios de transporte (pass 10)", covers := [.useOfGoods],
     run := fun args g prev =>
       vehicleTaxCharges p10esIedmt g (firstOnly := true) },
   { name := "5200 Impuesto sobre vehículos de tracción mecánica (pass 10)", covers := [.useOfGoods],
     run := fun args g prev =>
       ivtmCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["ES 5200 Impuesto especial sobre determinados medios de transporte pass 10: BOE texto consolidado, fetched 2026-11-21 (`es/law/iedmt_ley38_1992.txt`) (grade A)", "ES 5200 Impuesto sobre vehículos de tracción mecánica pass 10: TRLRHL art. 95.1 national tariff + 15 Alicante-province municipalities (SUMA Gestión Tributaria official calculator 2026-11-27, art. 95.4 coefficient) (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if true then ["6000 Other taxes recorded by the registry: not modelled (grade C: the registry's row (background, not a read text); not modelled)"] else [])
  ++ (if !(vehicleTaxUnknown "Impuesto especial sobre determinados medios de transporte" p10esIedmt g).isEmpty then ["5200 Impuesto especial sobre determinados medios de transporte: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.newReg && !(p10esIedmt.any (·.selects g.year v))) then ["5200 IEDMT: a new vehicle does not match a modeled fuel/CO2/vehicle-kind case; motor type/count or a special statutory category may control (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.newReg && (v.co2GKm < 0 || v.co2GKm > 120) && (v.fuel == .electric || v.fuel == .hydrogen || v.fuel == .other || v.fuel == .unknown)) then ["5200 IEDMT: Ley 38/1992 art. 70.1 epígrafe 1.º b) requires a single non-combustion motor; motor type/count is not an input, so this vehicle's CO2 tier is unmodelled (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.newReg) then ["5200 IEDMT: the vehicle's value is taken as the VAT base of its acquisition (art. 69 a)); a used car first registered in Spain (art. 69 b), market value) is not distinguished; Península rates (no Canarias, no autonomous rates)"] else [])
  ++ (if !(vehicleTaxUnknown "Impuesto sobre vehículos de tracción mecánica" p10esIvtmAll g).isEmpty then ["5200 Impuesto sobre vehículos de tracción mecánica: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if !(vehicleTaxUnmatched "Impuesto sobre vehículos de tracción mecánica" p10esIvtmAll g).isEmpty then ["5200 Impuesto sobre vehículos de tracción mecánica: a vehicle no rule reaches: vehicles other than turismos (autobuses, camiones, tractores, remolques, ciclomotores y motocicletas) (grade C)"] else [])
  ++ (if !g.vehicles.isEmpty then ["5200 IVTM: the municipal coefficient (TRLRHL art. 95.4) is modelled for 15 Alicante-province municipalities (SUMA official calculator 2026); other municipalities use the national tariff (art. 95.1); bonificaciones (art. 95.6) are not applied"] else [])
  ++ (if g.vehicles.any (fun vehicle => vehicle.months < 12 && (firstAcquisitionQuarters? g.year vehicle).isNone) then ["5200 IVTM: monthly estimate without matching first-registration and acquisition dates and confirmed year-end holding; definitive deregistration and registered theft require separate facts (TRLRHL art. 96.3)"] else [])

-- provenance: official-example (cited, unverified)
#guard (p10esIedmtR 120 159 475 "").amount 2025 { kind := "car", co2GKm := 140, value := 30000, firstRegYear := 2025 } == 1425
#guard ((p10esIedmt.filter (·.computes 2025 { kind := "car", co2GKm := 120, value := 30000, fuel := .petrol, firstRegYear := 2025, newReg := true })).head!).amount 2025 { kind := "car", co2GKm := 120, value := 30000, fuel := .petrol, firstRegYear := 2025 } == 0
#guard ((p10esIedmt.filter (·.computes 2025 { kind := "car", co2GKm := 160, value := 30000, fuel := .petrol, firstRegYear := 2025, newReg := true })).head!).amount 2025 { kind := "car", co2GKm := 160, value := 30000, fuel := .petrol, firstRegYear := 2025 } == 2925
#guard ((p10esIedmt.filter (·.computes 2025 { kind := "car", co2GKm := 200, value := 30000, fuel := .diesel, firstRegYear := 2025, newReg := true })).head!).amount 2025 { kind := "car", co2GKm := 200, value := 30000, fuel := .diesel, firstRegYear := 2025 } == 4425
#guard (p10esIedmt.filter (·.computes 2025 { kind := "car", co2GKm := 150, value := 30000, fuel := .petrol, firstRegYear := 2020 })).isEmpty
#guard p10esIvtmT.amount 7 == 1262
#guard p10esIvtmT.amount 11 == 3408
#guard p10esIvtmT.amount 12 == 7194
#guard p10esIvtmT.amount 20 == 11200
-- ELX 03065: HP 5 → 23.44 EUR (lt8 band: 2344 cents)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (sumaMunicipalIvtmTable 2344 6336 13380 16664 20828).amount 5 == 2344
-- ELX 03065: HP 8 → 63.36 EUR (8to11 band: 6336 cents)
#guard (sumaMunicipalIvtmTable 2344 6336 13380 16664 20828).amount 8 == 6336
-- ORIHUELA 03099: HP 8 → 50.00 EUR (8to11 band: 5000 cents)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (sumaMunicipalIvtmTable 1805 5000 10620 13670 16380).amount 8 == 5000
-- SANT VICENT DEL RASPEIG 03122: HP 20 → 224.00 EUR (ge20 band: 22400 cents) = 2 × 11200 ✓
#guard (sumaMunicipalIvtmTable 2524 6782 14316 17832 22400).amount 20 == 22400
-- National default: HP 11 → 34.08 EUR (3408 cents)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (p10esIvtm.head!).amount 2025 { kind := "car", fiscalHp := 11, fuel := .petrol, firstRegYear := 2019 } == 34

/-- Test helper: parse one JSON input line (empty entity on a parse error). -/
private def otherTestLine (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => { id := "x", household := default })
  | .error _ => { id := "x", household := default }

-- provenance: statute (Ordenanza fiscal IVTM Elx art. 2.1(a), BOP Alicante nº 241 de 19.12.2023, held
-- exchange/law/ES/elx_bop_2023_010831.pdf sha256 02a99d862660f2e8…, in force 1.1.2024 and unchanged for 2026 in the
-- held texts: «De menos de 8 caballos fiscales 23,44 / De 8 hasta 11,99 … 63,36 / De 12 hasta 15,99 … 133,80 /
-- De 16 hasta 19,99 … 166,64 / De 20 caballos fiscales en adelante 208,28»). Band edges 7|8, 11|12, 15|16, 19|20 hp, in cents.
#guard [7,8,11,12,15,16,19,20].map (fun h => ((p10esIvtmAll.find? (·.region == "03065")).get!).basic 2026 {kind := .car, fiscalHp := h, region := "03065"}) == [2344, 6336, 6336, 13380, 13380, 16664, 16664, 20828]
-- provenance: statute (same Elx art. 2.1(a): 20 hp «208,28» EUR; whole-year amount in EUR rounded down = 208; no further coefficient)
#guard ((p10esIvtmAll.find? (·.region == "03065")).get!).yearAmount 2026 {kind := .car, fiscalHp := 20, region := "03065"} == 208
-- provenance: statute (TRLRHL art. 95.1 A) «De 20 caballos fiscales en adelante 112,00», no municipal coefficient: 112 EUR)
#guard (p10esIvtm.head!).yearAmount 2026 {kind := .car, fiscalHp := 20} == 112
-- provenance: statute (TRLRHL arts. 95.1 A), 96.1–3: first acquisition on 10.5.2026, held to 31.12.2026: period starts
-- in the 2nd quarter, «por trimestres naturales»: quarters II–IV = 3; 112,00 × 3/4 = 84,00 EUR = 8 400 cents)
#guard (ivtmCharges (otherTestLine "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":45}],\"children\":[]},\"assets\":[{\"kind\":\"vehicle\",\"value\":30000,\"vehicleKind\":\"car\",\"fiscalHp\":20,\"fuel\":\"petrol\",\"firstRegYear\":2026,\"firstRegDate\":\"2026-05-10\",\"heldFrom\":\"2026-05-10\",\"heldTo\":\"2026-12-31\",\"months\":8}]}")).map (·.due) == [84]
#guard (ivtmCharges (otherTestLine "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":45}],\"children\":[]},\"assets\":[{\"kind\":\"vehicle\",\"value\":30000,\"vehicleKind\":\"car\",\"fiscalHp\":20,\"fuel\":\"petrol\",\"firstRegYear\":2026,\"firstRegDate\":\"2026-05-10\",\"heldFrom\":\"2026-05-10\",\"heldTo\":\"2026-12-31\",\"months\":8}]}")).all (fun c => (c.statute.splitOn "3/4 trimestres naturales; cuota (céntimos): 8400").length == 2)
-- provenance: statute (TRLRHL art. 96.3 needs the holding to the year end; held only to 30.12.2026 the quarter rule is not
-- applied: the kernel's monthly estimate 112 × 8/12 = 74,67 → 74 EUR, flagged grade C)
#guard (ivtmCharges (otherTestLine "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":45}],\"children\":[]},\"assets\":[{\"kind\":\"vehicle\",\"value\":30000,\"vehicleKind\":\"car\",\"fiscalHp\":20,\"fuel\":\"petrol\",\"firstRegYear\":2026,\"firstRegDate\":\"2026-05-10\",\"heldFrom\":\"2026-05-10\",\"heldTo\":\"2026-12-30\",\"months\":8}]}")).map (·.due) == [74]
#guard (unsupported [] (otherTestLine "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":45}],\"children\":[]},\"assets\":[{\"kind\":\"vehicle\",\"value\":30000,\"vehicleKind\":\"car\",\"fiscalHp\":20,\"fuel\":\"petrol\",\"firstRegYear\":2026,\"firstRegDate\":\"2026-05-10\",\"heldFrom\":\"2026-05-10\",\"heldTo\":\"2026-12-30\",\"months\":8}]}")).any (fun m => (m.splitOn "5200 IVTM: monthly estimate").length == 2)
-- provenance: statute (Elx art. 2.1(a) + TRLRHL art. 96.1: a car held the whole year in Elx: 4/4 quarters, 63,36 EUR → 63)
#guard (ivtmCharges (otherTestLine "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":45}],\"children\":[]},\"assets\":[{\"kind\":\"vehicle\",\"value\":30000,\"vehicleKind\":\"car\",\"fiscalHp\":8,\"fuel\":\"petrol\",\"firstRegYear\":2019,\"region\":\"03065\"}]}")).all (fun c => c.due == 63 && (c.statute.splitOn "Elx art. 2.1(a), BOP 241 de 19.12.2023; TRLRHL art. 96; 4/4").length == 2)
-- provenance: statute (Ley 38/1992 art. 70.1 epígrafe 1.º b): the 0 % tier above 120 g/km needs a single non-combustion
-- motor; an electric car of 121 g/km is flagged, a whole-year used car is not flagged for part-year months)
#guard (unsupported [] (otherTestLine "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":45}],\"children\":[]},\"assets\":[{\"kind\":\"vehicle\",\"value\":30000,\"vehicleKind\":\"car\",\"co2GKm\":121,\"fiscalHp\":20,\"fuel\":\"electric\",\"firstRegYear\":2026}]}")).any (fun m => (m.splitOn "art. 70.1 epígrafe 1.º b) requires").length == 2)
#guard !((unsupported [] (otherTestLine "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":45}],\"children\":[]},\"assets\":[{\"kind\":\"vehicle\",\"value\":30000,\"vehicleKind\":\"car\",\"fiscalHp\":8,\"fuel\":\"petrol\",\"firstRegYear\":2019,\"region\":\"03065\"}]}")).any (fun m => (m.splitOn "monthly estimate").length == 2))

end EsGlobal.Other
