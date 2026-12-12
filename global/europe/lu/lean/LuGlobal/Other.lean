import LuGlobal.Pit
import TaxKernel.Global2

/-!
# LU 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes recorded by the registry (Taxe d'abonnement on funds (0.05 %/0.01 %)): tried the registry's row (background, not a read text); not modelled; would unlock: the statutes named in the registry row

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: minor here: taxe d'abonnement concerns funds only

* **6000 not levied (cited, gap pass, grade B)**: European Commission TEDB, LU: list of the taxes in force on 1.7.2025 (types other direct and other indirect; taxIds 391, 392, 788, 4003, 398, 403, 2502) read against the OECD Revenue Statistics Interpretative Guide (Revenue Statistics 2021 edition, Internet Archive 2022-12-15, `tools/in_gap/oecd_interpretative_guide_wb20221215.pdf`) § 85 (6000: taxes on bases other than those of headings 1000-5000): none of the taxes the TEDB lists for 2025 is levied on a base outside headings 1000-5000: inheritance tax 4300; wealth tax (companies) 4200 (§ 51); withholding taxes on interest and capital income 1100 / 1200; insurance tax 5126; registration taxes 4400; tax on motor vehicles 5200; the registry's item, the taxe d'abonnement, is levied on the net assets of investment funds: a 4200 tax on corporate net wealth (§ 51), not 6000, outside the modelled entities (TEDB searches for the situation on 1.7.2025 (held as `tools/in_gap/tedb/search_*`))

* **6000: absence withdrawn (gap pass 2)**: gap pass 2: the cited absence of the gap pass (TEDB list read against the guide) is withdrawn: OECD Revenue Statistics detailed table (sdmx.oecd.org, OECD.CTP.TPS DSD_REV_OECD@DF_REVLUX v2.0, fetched 2026-11-22 with a plain research user-agent, copy `tools/in_gap2/oecd/LUX.csv`, SHA256SUMS; general government S13; 2025 not yet published) books revenue under heading 6000: 6100 chancellery stamps, taxes on electricity production and distribution, natural gas consumption, water, foreign-affairs services (34,2 million EUR in 2024); the national taxes behind it not read
-/

namespace LuGlobal.Other
open TaxKernel TaxKernel.Global

/-! 2025 fix (builder 5, research c2025/lu.json entry 6): taxe sur les véhicules routiers, loi modifiée du 22 décembre
2006 art. 36 (1) (as replaced by loi du 15 décembre 2020) and RGD du 22 décembre 2006 (Mémorial A 244) art. 2 and annexe 1,
annexe 2 as replaced by RGD du 21 décembre 2012:
* M1 first registered from 1.1.2001: taxe = a x b x c (a: CO2 g/km of the vehicle's certificate (NEDC before 2021, WLTP
  from 1.1.2021: the input's figure as given); b 0,9 diesel, 0,6 other; c 0,5 up to 90 g/km, + 0,10 per further started
  10 g/km (annexe 1 table)), rounded down to the euro (annexe 1 example: diesel 145 g/km 143, petrol 95), at least 30 EUR
  (art. 2 (5) as replaced by RGD 21.12.2012);
* M1 first registered before 2001: per started 100 cm3, by the total displacement: non-diesel 6,00 / 7,00 / 9,50 / 11,50
  / 12,50, diesel 6,00 / 7,00 / 10,50 / 13,50 / 15,00 EUR (to 1 600, 2 000, 3 000, 4 000 cm3, above) (art. 2 (4));
* electric or fuel-cell M1: 30 EUR (art. 10 as replaced by RGD 21.12.2012); hybrids are taxed on their piston fuel: a
  hybrid in the input is read as non-diesel (B).
Months held: x months / 12 (a part year is refunded by twelfths). Not modelled (C): motorcycles, buses, goods vehicles
(arts. 38-40, RGD annexes 3-5), the 125 EUR refund for households of at least five (art. 36 (2)). -/
def vrNm : String := "Taxe sur les véhicules routiers"
def vrOther : List VehicleFuel := [.petrol, .lpg, .cng, .hybrid, .pluginHybrid, .other]
def vrSt : String := "loi modifiée du 22.12.2006 art. 36 (1); RGD du 22.12.2006 art. 2, annexe 1"
/-- CO2 band `(lo, hi]` with b x 10 and c x 10 -/
def vrCo2 (fuels : List VehicleFuel) (b10 c10 lo hi : Int) : VehicleTax :=
  { name := vrNm, kinds := ["car"], fuels := fuels, regFrom := 2001, «when» := [(.co2GKm, lo, hi)],
    parts := [(.co2GKm, QtyTable.perUnit (b10 * c10) 100)], minAmount := 30,
    statute := s!"{vrSt}: a x b x c, b = 0,{b10}, c = {c10}/10 for CO2 above {lo} up to {hi} g/km, rounded down to the euro, at least 30 EUR" }
def vrBands (fuels : List VehicleFuel) (b10 : Int) : List VehicleTax :=
  vrCo2 fuels b10 5 (-1) 90 :: ((List.range 120).map fun (n : Nat) => (n : Int)).map fun i => vrCo2 fuels b10 (6 + i) (90 + 10 * i) (100 + 10 * i)
/-- before 2001: per started 100 cm3 (rate in cents) -/
def vrCcm (fuels : List VehicleFuel) (lo hi cents : Int) (d : String) : VehicleTax :=
  { name := vrNm, kinds := ["car"], fuels := fuels, regTo := 2000, «when» := [(.engineCcm, lo, hi)],
    parts := [(.engineCcm, QtyTable.perUnit cents 10000 100)], minAmount := 30,
    statute := s!"RGD du 22.12.2006 art. 2 (4) and annexe 2 (RGD du 21.12.2012): M1 first registered before 2001, {d}, {cents / 100},{cents % 100 / 10}{cents % 10} EUR per started 100 cm3" }
def vr25 : List VehicleTax :=
  vrBands [.diesel] 9 ++ vrBands vrOther 6
  ++ [vrCcm vrOther (-1) 1600 600 "non-diesel up to 1 600 cm3", vrCcm vrOther 1600 2000 700 "non-diesel 1 601-2 000 cm3",
      vrCcm vrOther 2000 3000 950 "non-diesel 2 001-3 000 cm3", vrCcm vrOther 3000 4000 1150 "non-diesel 3 001-4 000 cm3",
      vrCcm vrOther 4000 VehicleTax.noBound 1250 "non-diesel above 4 000 cm3",
      vrCcm [.diesel] (-1) 1600 600 "diesel up to 1 600 cm3", vrCcm [.diesel] 1600 2000 700 "diesel 1 601-2 000 cm3",
      vrCcm [.diesel] 2000 3000 1050 "diesel 2 001-3 000 cm3", vrCcm [.diesel] 3000 4000 1350 "diesel 3 001-4 000 cm3",
      vrCcm [.diesel] 4000 VehicleTax.noBound 1500 "diesel above 4 000 cm3",
      { name := vrNm, kinds := ["car"], fuels := [.electric, .hydrogen], fixed := 30,
        statute := "RGD du 22.12.2006 art. 10 (RGD du 21.12.2012 art. 2): electric or fuel-cell M1, 30 EUR a year" }]
def vrF (rules : List VehicleTax) : Family :=
  { name := "5200 Taxe sur les véhicules routiers", covers := [.useOfGoods], run := fun _ g _ => vehicleTaxCharges rules g }
/-- the 5200 lines: the 2025 line as it was when the entity has no vehicle -/
def vrNotes (noVeh : List String) (g : CanonGlobal) : List String :=
  if g.vehicles.isEmpty then noVeh else
  vehicleTaxUnknown vrNm vr25 g
  ++ (if g.vehicles.any (fun v => v.kind != "car") then ["5200 taxe sur les véhicules routiers: vehicles other than M1 (motorcycles, buses, goods vehicles, RGD annexes 3-5) not computed (grade C)"] else [])
  ++ ["5200 taxe sur les véhicules routiers: the 125 EUR refund for households of at least five (art. 36 (2)) not applied; a hybrid is read as non-diesel (B)"]
/-- guards: the sum over the rules that compute vehicle `v` in year `y` -/
def vrSum (ts : List VehicleTax) (y : Nat) (v : Vehicle) : Int :=
  (ts.filter (·.computes y v)).foldl (fun a t => a + t.amount y v) 0

def families : List Family := [vrF vr25]

def absent : List Absent :=
  []

def notes : List String := ["LU 6000 gap pass 2: cited absence withdrawn (OECD Revenue Statistics book revenue under 6000)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  vrNotes [] g
  ++ (if true then ["6000 Other taxes (6000): not modelled (grade C: gap pass 2, OECD Revenue Statistics book revenue under 6000)"] else [])


-- 2025 fix guards (builder 5): annexe 1 examples (diesel / petrol 145 g/km, 2015: 143 / 95); band edges 90 / 91 g/km
-- (petrol: 90 x 0,6 x 0,5 = 27 -> minimum 30; 91 x 0,6 x 0,6 = 32,76 -> 32); diesel 200 / 201 (x 0,9 x 1,6 = 288;
-- x 0,9 x 1,7 = 307,53 -> 307);
-- before 2001: petrol 1 650 cm3 17 x 7 = 119, diesel 2 400 cm3 24 x 10,50 = 252, 550 cm3 6 x 6 = 36; electric 30;
-- no CO2 given (2015): nothing computed; a motorcycle: none
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vrSum vr25 2025 { kind := "car", fuel := .diesel, co2GKm := 145, firstRegYear := 2015 } == 143
#guard vrSum vr25 2025 { kind := "car", fuel := .petrol, co2GKm := 145, firstRegYear := 2015 } == 95
#guard vrSum vr25 2025 { kind := "car", fuel := .petrol, co2GKm := 90, firstRegYear := 2015 } == 30
#guard vrSum vr25 2025 { kind := "car", fuel := .petrol, co2GKm := 91, firstRegYear := 2015 } == 32
#guard vrSum vr25 2025 { kind := "car", fuel := .diesel, co2GKm := 200, firstRegYear := 2021 } == 288
#guard vrSum vr25 2025 { kind := "car", fuel := .diesel, co2GKm := 201, firstRegYear := 2021 } == 307
#guard vrSum vr25 2025 { kind := "car", fuel := .petrol, engineCcm := 1650, firstRegYear := 1998 } == 119
#guard vrSum vr25 2025 { kind := "car", fuel := .diesel, engineCcm := 2400, firstRegYear := 1998 } == 252
#guard vrSum vr25 2025 { kind := "car", fuel := .petrol, engineCcm := 550, firstRegYear := 1995 } == 36
#guard vrSum vr25 2025 { kind := "car", fuel := .electric, firstRegYear := 2022 } == 30
#guard vrSum vr25 2025 { kind := "car", fuel := .petrol, engineCcm := 1600, firstRegYear := 2015 } == 0
#guard vrSum vr25 2025 { kind := "motorcycle", fuel := .petrol, engineCcm := 600, firstRegYear := 2015 } == 0
-- 2026 (.same): the same amounts in 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vrSum vr25 2026 { kind := "car", fuel := .diesel, co2GKm := 145, firstRegYear := 2015 } == 143

end LuGlobal.Other
