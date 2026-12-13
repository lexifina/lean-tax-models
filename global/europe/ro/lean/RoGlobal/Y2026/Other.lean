import RoGlobal.Other

/-!
# RO 2026: impozitul pe mijloacele de transport (5200), builder 5, errata reviewer L ro 6

Codul fiscal art. 470 alin. (2) table as replaced from 1.1.2026 (OUG 78/2025 art. I pct. 2; Legea 239/2025 art. XII
pct. 44, 46; Portal Legislativ form of 18.10.2026, read by research reviewer L): cars pay for each group of 200 cmc or
fraction of it an amount that now depends on the pollution norm, in the columns non-euro / Euro 0-3, Euro 4, Euro 5,
Euro 6, hibride > 50 g CO2/km:
* up to 1.600 cmc 19,5 / 18,8 / 17,6 / 16,5 / 16,2 lei ("Autoturisme cu capacitatea cilindrică de până la 1.600 cmc
  inclusiv 19,5 18,8 17,6 16,5 16,2");
* 1.601-2.000 cmc 29,7 / 28,5 / 26,7 / 25,1 / 24,6; 2.001-2.600 cmc 92,2 / 88,6 / 82,8 / 77,8 / 76,3;
  2.601-3.000 cmc 182,9 / 172,8 / 154,1 / 151,2 / 149,8; above 3.000 cmc 319,0 / 297,3 / 294,4 / 290,0 / 275,5.
Readofficialconsolidated470(2)firsttworows: motorcycles/tricycles/quadricycles up to1600at19.5/18.8/17.6/16.5/16.2, above1600at22.1/21.3/19.9/18.7/18.4lei per200cmc. Read470(3^1):electric40lei/year from1Jan2026. Missing pollution data and unsupported classifications are not computed; no previous-year tariff is substituted. Hydrogen fuel alone does not establish electric propulsion. Hybrids at or below50g/km use HCGMB514/2025 art.4 only with an explicit Bucharest tax-municipality fact; elsewhere the council decision is required. See owners/RO/BUCHAREST_VEHICLE_REVIEW.md. Art.491(1) excludes the 2026 amounts in art.470(2)/(3^1) from annual indexation. Municipal art.489 quotas remain unmodelled. Art.471(1): ordinary prior-31-December ownership entails the full annual amount; no months-held proration. Sources, year versions, hashes and conditions: global/owners/RO/VEHICLE_ANNUAL_REVIEW.md.
-/

namespace RoGlobal.Y2026.Other
open TaxKernel TaxKernel.Global RoGlobal.Other

def st26 : String := "Codul fiscal art. 470 alin. (2) tabel from 1.1.2026 (OUG 78/2025 art. I pct. 2; Legea 239/2025 art. XII pct. 44, 46; errata reviewer L ro 6)"

/-- one cell: cars with `lo < cmc ≤ hi` and the column's condition; `r10` tenths of a leu per 200 cmc or fraction -/
def cell (fs : List VehicleFuel) (w : List (VehicleAttr × Int × Int)) (lo hi r10 : Int) (col : String) : VehicleTax :=
  { name := "Impozitul pe mijloacele de transport", kinds := [.car], fuels := fs, «when» := [(.engineCcm, lo, hi)] ++ w, parts := [(.engineCcm, QtyTable.perUnit r10 2000 (step := 200))], proRata := false, level := .local, statute := st26 ++ s!": {col}, {r10 / 10},{r10 % 10} lei/200 cmc" }

/-- the five columns: Euro 0-3 (and non-euro), 4, 5, 6 for combustion cars; hybrids above 50 g CO2/km -/
def cols : List (List VehicleFuel × List (VehicleAttr × Int × Int) × String) :=
  [(p11roIce, [(.euroClass, -1, 3)], "non-euro / Euro 0-3"), (p11roIce, [(.euroClass, 3, 4)], "Euro 4"),
   (p11roIce, [(.euroClass, 4, 5)], "Euro 5"), (p11roIce, [(.euroClass, 5, 6)], "Euro 6"),
   (p11roHyb, [(.co2GKm, 50, VehicleTax.noBound)], "hibride > 50 g CO2/km")]

/-- the rows: (lo, hi] cmc and the five amounts in tenths of a leu -/
def rows : List (Int × Int × List Int) :=
  [(-1, 1600, [195, 188, 176, 165, 162]), (1600, 2000, [297, 285, 267, 251, 246]), (2000, 2600, [922, 886, 828, 778, 763]),
   (2600, 3000, [1829, 1728, 1541, 1512, 1498]), (3000, VehicleTax.noBound, [3190, 2973, 2944, 2900, 2755])]

def cars26 : List VehicleTax :=
  rows.flatMap fun (lo, hi, rs) => (cols.zip rs).map fun ((fs, w, col), r) => cell fs w lo hi r col

def motorcycleRows26 : List (Int × Int × List Int) :=
  [(-1, 1600, [195, 188, 176, 165, 162]), (1600, VehicleTax.noBound, [221, 213, 199, 187, 184])]

def motorcycles26 : List VehicleTax :=
  motorcycleRows26.flatMap fun (lo, hi, rs) => (cols.zip rs).map fun ((fs, w, col), r) =>
    { cell fs w lo hi r col with kinds := [.motorcycle, .tricycle, .quadricycle], proRata := false }

/- Code470(2) row7,2026: "Autobuze, autocare, microbuze", amounts
"31,2 30,0 28,1 26,4 25,9" lei per started200cc in the five columns.
Article491(1) excludes these2026amounts from indexation. Municipal quotas and
special uses remain unpriced/qualified; sources: owners/RO/VEHICLE_BUS_REVIEW.md. -/
def buses26 : List VehicleTax :=
  (cols.zip [312, 300, 281, 264, 259]).map fun ((fs, w, col), r) =>
    { cell fs w 0 VehicleTax.noBound r col with kinds := [.bus, .coach, .minibus] }

def veh26 : List VehicleTax :=
  [{ name := "Impozitul pe mijloacele de transport", kinds := [.car, .motorcycle, .tricycle, .quadricycle, .bus, .coach, .minibus], fuels := [.electric], fixed := 40, proRata := false, level := .local, statute := "Codul fiscal470(3^1), Legea239/2025artXII46:40lei/year from1January2026" }]
  ++ buses26
  ++ cars26 ++ motorcycles26

/- Code470(2)/(3)/(3^1), in force2026: use the current table only.
Source quotes/year hashes and unpriced classifications: owners/RO/VEHICLE_COVERAGE_REVIEW.md. -/
def coverageNotes26 (g : CanonGlobal) : List String :=
  g.vehicles.zipIdx.filterMap fun (v, i) =>
    if !vehicleAnnualEligible g i || (vehicleCouncilTaxes veh26 g i).any (·.computesIn g v) then none else
    some s!"5200 vehicle {i + 1}: no supported 2026 tariff with the supplied type, propulsion, capacity and pollution/CO2 facts; low-emission hybrid council relief and hydrogen propulsion classification are not established. No previous-year tariff is substituted (not computed; grade C)"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5200 Impozitul pe mijloacele de transport (pass 11)", covers := [.useOfGoods],
     run := fun args g prev =>
       annualVehicleCharges veh26 g
 }]

set_option linter.unusedVariables false in
def baseUnsupported (args : List String) (g : CanonGlobal) : List String :=
  vehicleOrdinaryScopeNotes g ++
  vehicleRoundingNotes veh26 g ++
  coverageNotes26 g ++
  vehicleAnnualScopeNotes g ++
  (if !(vehicleTaxUnknown "Impozitul pe mijloacele de transport" veh26 g).isEmpty then ["5200 Impozitul pe mijloacele de transport 2026: a vehicle lacks an attribute the rate needs (engine cmc, Euro class, CO2 for a hybrid) (grade C)"] else [])
  ++ (if !(vehicleTaxUnmatched "Impozitul pe mijloacele de transport" veh26 g).isEmpty then ["5200 Impozitul pe mijloacele de transport 2026: a vehicle no rule reaches: missingpollutionnorm, lorries, trailers, hybrids up to 50 g CO2/km, Euro 7, other kinds (grade C)"] else [])
  ++ (if !g.vehicles.isEmpty then ["5200 2026: art. 491 (1) excludes art. 470 (2) and (3^1) amounts from annual indexation. Municipal additional quotas under art. 489 and council-specific reliefs are not represented; no municipality rate is certified."] else [])
  ++ (if !g.vehicles.isEmpty then ["5200 ordinary annual vehicle tax: roOwnedPreviousDec31 and roRegisteredPreviousDec31 state ownership and Romanian registration on the previous 31 December. Both are assumed true when absent. Current registrationCountry, physical country, firstRegYear and monthsHeld do not replace those dated facts. A false dated fact removes only the ordinary prior-year charge. Financial leasing and explicitly flagged 2026 art.471(1^1)/(4^1) exceptions are not computed; other relief and municipal-rate limitations remain."] else [])

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  if !vehicleHasCouncilInput g then baseUnsupported args g else
  vehicleOrdinaryScopeNotes g ++ vehicleRoundingNotes veh26 g ++ coverageNotes26 g ++
  vehicleAnnualScopeNotes g ++ vehicleCouncilNotes veh26 g

/-- guards: the amount of the first tax of `ts` that computes vehicle `v` in 2026 (-1: none computes it) -/
def amt26 (ts : List VehicleTax) (v : Vehicle) : Int :=
  match ts.find? (·.computes 2026 v) with
  | some t => t.amount 2026 v
  | none => -1

-- 1 598 cmc petrol Euro 6: 8 x 16,5 = 132 (2025: 8 x 8 = 64)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amt26 veh26 { kind := "car", fuel := .petrol, engineCcm := 1598, euroClass := 6, firstRegYear := 2019 } == 132
#guard p11amt p11roVeh { kind := "car", fuel := .petrol, engineCcm := 1598, firstRegYear := 2019 } == 64
-- band edges: 1 600 Euro 3: 8 x 19,5 = 156; 2 000 Euro 4: 10 x 28,5 = 285; 3 000 Euro 6: 15 x 151,2 = 2 268; 3 200 non-euro: 16 x 319 = 5 104
#guard amt26 veh26 { kind := "car", fuel := .petrol, engineCcm := 1600, euroClass := 3, firstRegYear := 2005 } == 156
#guard amt26 veh26 { kind := "car", fuel := .diesel, engineCcm := 2000, euroClass := 4, firstRegYear := 2008 } == 285
#guard amt26 veh26 { kind := "car", fuel := .diesel, engineCcm := 3000, euroClass := 6, firstRegYear := 2019 } == 2268
#guard amt26 veh26 { kind := "car", fuel := .petrol, engineCcm := 3200, euroClass := 0, firstRegYear := 1995 } == 5104
#guard p11amt p11roVeh { kind := "car", fuel := .diesel, engineCcm := 3000, firstRegYear := 2019 } == 2160
-- hybrid, 2 000 cmc, 100 g CO2/km: 10 x 24,6 = 246; electric 0; motorcycle and a car without its Euro class: no rule
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amt26 veh26 { kind := "car", fuel := .hybrid, engineCcm := 2000, co2GKm := 100, firstRegYear := 2021 } == 246
#guard amt26 veh26 { kind := "car", fuel := .electric, firstRegYear := 2023 } == 40
#guard amt26 veh26 { kind := "motorcycle", fuel := .petrol, engineCcm := 1800, firstRegYear := 2020 } == -1
#guard amt26 veh26 { kind := "car", fuel := .petrol, engineCcm := 1598, firstRegYear := 2019 } == -1
#guard cars26.length == 25

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amt26 veh26 { kind := "motorcycle", fuel := .petrol, engineCcm := 250, euroClass := 6, firstRegYear := 2023 } == 33
#guard amt26 veh26 { kind := "motorcycle", fuel := .petrol, engineCcm := 1800, euroClass := 6, firstRegYear := 2023 } == 168
end RoGlobal.Y2026.Other

-- B7 statute tests: begin (lei, 2026; expected values by arithmetic from the anchored Codul fiscal art. 470 (2) rows (RoGlobal/Anchors.lean); not the model's output)
section B7Moto
open TaxKernel TaxKernel.Global
private def b7v (cc : Int) (euro : Nat) : CanonGlobal :=
  { id := "v", year := 2026, entity := .household, household := { id := "v" },
    assets := [{ kind := .vehicle, value := 0 }],
    raw := Lean.Json.mkObj [("assets", Lean.Json.arr #[Lean.Json.mkObj [
      ("kind", "vehicle"), ("vehicleKind", "motorcycle"), ("engineCcm", cc), ("fuel", "petrol"), ("euroClass", euro), ("firstRegYear", (2020 : Nat)), ("months", (12 : Nat))]])] }
/- Codul fiscal art. 470 alin. (2) rows 1-2 (OUG 78/2025, from 1.1.2026): motorcycles, tricycles and quadricycles up to
   1 600 cmc 19,5 / 18,8 / 17,6 / 16,5 lei (non-euro or Euro 0-3 / Euro 4 / Euro 5 / Euro 6), above 1 600 cmc
   22,1 / 21,3 / 19,9 / 18,7 lei, for each 200 cmc or fraction. 1 200 cmc (6 groups): Euro 3 117, Euro 6 99; 2 000 cmc (10 groups): Euro 4 213, Euro 6 187. -/
-- provenance: statute (Codul fiscal art. 470 alin. (2), via anchor anchor_RoGlobal_Y2026_Other_motorcycleRows26)
#guard [(1200, 3), (1200, 6), (2000, 4), (2000, 6)].map (fun ((cc, e) : Int × Nat) => (vehicleTaxCharges RoGlobal.Y2026.Other.motorcycles26 (b7v cc e) true).map (·.due)) == [[117], [99], [213], [187]]
end B7Moto
-- B7 statute tests: end

-- O3C statute tests (buses, 2026): begin
section O3CBus
open RoGlobal.Y2026.Other
/- Codul fiscal art. 470 alin. (2) row 7 (OUG 78/2025, from 1.1.2026; held law/cf_20261211.txt): "Autobuze, autocare,
   microbuze 31,2 30,0 28,1 26,4 25,9" lei per 200 cmc or fraction (non-euro or Euro 0-3 / Euro 4 / Euro 5 / Euro 6 /
   hybrid > 50 g CO2/km). 2 000 cmc = 10 groups: 312 / 300 / 281 / 264 / 259; 1 899 cmc = 10 groups (fraction counts):
   264; coach 10 837 cmc = 55 groups x 26,4 = 1 452. -/
-- provenance: statute (Codul fiscal art. 470 alin. (2) row 7, in force 2026)
#guard [((2000 : Int), (0 : Nat)), (2000, 4), (2000, 5), (2000, 6), (1899, 6)].map (fun (p : Int × Nat) => amt26 veh26 { kind := "bus", fuel := .diesel, engineCcm := p.1, euroClass := p.2, firstRegYear := 2015 }) == [312, 300, 281, 264, 264]
-- provenance: statute (Codul fiscal art. 470 alin. (2) row 7, hybrid column, in force 2026)
#guard amt26 veh26 { kind := "bus", fuel := .hybrid, engineCcm := 2000, co2GKm := 120, firstRegYear := 2021 } == 259
-- provenance: statute (Codul fiscal art. 470 alin. (2) row 7, Euro 6, in force 2026)
#guard amt26 veh26 { kind := "coach", fuel := .diesel, engineCcm := 10837, euroClass := 6, firstRegYear := 2021 } == 1452
end O3CBus
-- O3C statute tests (buses, 2026): end
