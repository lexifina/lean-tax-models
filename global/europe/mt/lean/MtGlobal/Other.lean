import MtGlobal.Pit
import TaxKernel.Global2

/-!
# MT 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes (none recorded by the registry): tried registry row: no other notable tax; no provision read; would unlock: a statement in the statute or the tax authority's list of taxes for 2025

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: minor: no other national tax recorded by the registry; to confirm against the country's list of taxes

* **6000 not levied (cited, gap pass, grade B)**: European Commission TEDB, MT: list of the taxes in force on 1.7.2025 (types other direct and other indirect; taxIds 425, 431-433, 671-673, 678, 680, 1901, 4427) read against the OECD Revenue Statistics Interpretative Guide (Revenue Statistics 2021 edition, Internet Archive 2022-12-15, `tools/in_gap/oecd_interpretative_guide_wb20221215.pdf`) § 85 (6000: taxes on bases other than those of headings 1000-5000): none of the taxes the TEDB lists for 2025 is levied on a base outside headings 1000-5000: annual circulation tax 5200; gaming and lotteries 5126 (§ 72); duty on documents and transfers 4400 (immovables, property transfers) and 5126 (insurance policies); mobile telephony excise duty 5126; fees for rights of use 5200; motor vehicle registration tax 5200 (§ 83); cement excise 5121 (TEDB searches for the situation on 1.7.2025 (held as `tools/in_gap/tedb/search_*`))
-/

namespace MtGlobal.Other
open TaxKernel TaxKernel.Global

/-! 2025 fix (builder 5, research c2025/mt.json entry 7): annual circulation licence fee, Motor Vehicles Registration
and Licensing Act (Cap. 368) Fourth Schedule (legislation.mt consolidation through Act III of 2026, europe/mt/law/):
* item 1A: M1 registered 2009-2020, NEDC CO2 bands (up to 100, 130, 140, 150, 180, 220, 250, above) x year 0 .. 14+;
  petrol, and diesel with particulates <= 0,005 g/km (read as Euro class 5 or 6; a diesel without a Euro class or
  below 5 is not computed);
* item 1B: new M1 registered from 1.1.2021 (Category AA), WLTP CO2 bands (to 125, 175, 200, 225, 250, 275, 300, above),
  petrol and diesel, the same amounts (a used import first registered elsewhere before 2021 is not distinguished: B);
* item 2: M1 registered before 2009 by engine class (to 1 300, 1 449, 1 500, 1 800, 2 000 cc, above) x year 0 .. 19,
  petrol and diesel tables; a car older than year 19 is not computed (C);
* a car converted to autogas (fuel lpg): -10 % (each item), rounded down to the euro (B).
"Year" is read as the tax year minus the year of first registration. Not modelled (C): electric (item 11), hybrids,
motorcycles (item 3), caravans, hire and light passenger transport vehicles. -/
def lcNm : String := "Annual circulation licence fee"
/-- one table row: `(lo, hi]` of `a`, the fee of each year 0, 1, …; the last column open when `openLast` -/
def lcRow (st : String) (fuels : List VehicleFuel) (mult : Int) (rf rt : Nat) (a : VehicleAttr) (lo hi : Int)
    (fees : List Int) (openLast : Bool) (extra : List (VehicleAttr × Int × Int)) : List VehicleTax :=
  fees.zipIdx.map fun (fee, i) =>
    let last := openLast && i + 1 == fees.length
    { name := lcNm, kinds := ["car"], fuels := fuels, regFrom := rf, regTo := rt, multiplierBp := mult,
      «when» := [(a, lo, hi), (.age, (i : Int) - 1, if last then VehicleTax.noBound else (i : Int))] ++ extra, fixed := fee,
      statute := s!"Cap. 368 Fourth Schedule {st}: {fee} EUR, year {i}{if last then "+" else ""}{if mult == 10000 then "" else ", autogas -10 %"}" }
def lcTable (st : String) (fuels : List VehicleFuel) (mult : Int) (rf rt : Nat) (a : VehicleAttr) (edges : List Int)
    (rows : List (List Int)) (openLast : Bool) (extra : List (VehicleAttr × Int × Int) := []) : List VehicleTax :=
  let los := (-1 : Int) :: edges
  let his := edges ++ [VehicleTax.noBound]
  ((los.zip his).zip rows).flatMap fun ((lo, hi), fees) => lcRow st fuels mult rf rt a lo hi fees openLast extra
def lcFees : List (List Int) :=
  [[100, 100, 100, 100, 100, 125, 138, 151, 166, 183, 201, 221, 244, 268, 295],
   [125, 125, 125, 125, 125, 153, 166, 181, 198, 216, 236, 259, 283, 310, 339],
   [140, 140, 140, 140, 140, 170, 185, 202, 220, 240, 262, 286, 312, 342, 374],
   [160, 160, 160, 160, 160, 195, 213, 232, 253, 276, 302, 330, 361, 395, 433],
   [205, 205, 205, 205, 205, 250, 273, 297, 324, 354, 387, 424, 463, 507, 556],
   [275, 275, 275, 275, 275, 338, 369, 403, 441, 483, 528, 579, 634, 695, 762],
   [375, 375, 375, 375, 375, 463, 506, 554, 607, 666, 730, 800, 878, 963, 1057],
   [525, 525, 525, 525, 525, 650, 713, 781, 857, 940, 1032, 1125, 1125, 1125, 1125]]
def lc2P : List (List Int) :=
  [[90, 90, 90, 90, 90, 90, 90, 101, 102, 103, 104, 106, 107, 108, 110, 111, 113, 114, 116, 117],
   [120, 120, 120, 120, 120, 120, 120, 134, 136, 137, 139, 141, 143, 145, 147, 148, 150, 152, 154, 156],
   [135, 135, 135, 135, 135, 135, 135, 151, 154, 158, 161, 165, 168, 172, 176, 180, 184, 188, 192, 196],
   [145, 145, 145, 145, 145, 145, 145, 162, 167, 172, 177, 182, 187, 193, 199, 205, 211, 218, 225, 232],
   [225, 225, 225, 225, 225, 225, 225, 253, 256, 260, 263, 267, 271, 274, 278, 282, 286, 290, 294, 298],
   [395, 395, 395, 395, 395, 395, 395, 447, 453, 460, 466, 473, 479, 486, 493, 500, 507, 515, 522, 529]]
def lc2D : List (List Int) :=
  [[98, 98, 98, 98, 98, 98, 98, 109, 110, 112, 113, 115, 116, 118, 119, 121, 123, 124, 126, 127],
   [130, 130, 130, 130, 130, 130, 130, 145, 147, 149, 151, 155, 155, 157, 159, 161, 163, 166, 168, 170],
   [147, 147, 147, 147, 147, 147, 147, 164, 168, 172, 175, 179, 183, 187, 191, 196, 200, 205, 209, 214],
   [157, 157, 157, 157, 157, 157, 157, 175, 181, 186, 192, 198, 204, 210, 216, 223, 230, 237, 245, 252],
   [245, 245, 245, 245, 245, 245, 245, 276, 280, 283, 287, 291, 295, 299, 303, 308, 312, 316, 320, 325],
   [432, 432, 432, 432, 432, 432, 432, 489, 496, 503, 510, 517, 525, 532, 540, 548, 556, 563, 572, 580]]
def lcE1A : List Int := [100, 130, 140, 150, 180, 220, 250]
def lcE1B : List Int := [125, 175, 200, 225, 250, 275, 300]
def lcE2 : List Int := [1300, 1449, 1500, 1800, 2000]
def lc25 : List VehicleTax :=
  lcTable "item 1A (M1 2009-2020, NEDC CO2)" [.petrol] 10000 2009 2020 .co2GKm lcE1A lcFees true
  ++ lcTable "item 1A (M1 2009-2020, NEDC CO2)" [.lpg] 9000 2009 2020 .co2GKm lcE1A lcFees true
  ++ lcTable "item 1A (M1 2009-2020, NEDC CO2, diesel PM <= 0,005 g/km: Euro 5-6)" [.diesel] 10000 2009 2020 .co2GKm lcE1A lcFees true [(.euroClass, 4, VehicleTax.noBound)]
  ++ lcTable "item 1B (new M1 from 2021, WLTP CO2)" [.petrol, .diesel] 10000 2021 0 .co2GKm lcE1B lcFees true
  ++ lcTable "item 1B (new M1 from 2021, WLTP CO2)" [.lpg] 9000 2021 0 .co2GKm lcE1B lcFees true
  ++ lcTable "item 2 (M1 before 2009, petrol-engined, engine class)" [.petrol] 10000 0 2008 .engineCcm lcE2 lc2P false
  ++ lcTable "item 2 (M1 before 2009, petrol-engined, engine class)" [.lpg] 9000 0 2008 .engineCcm lcE2 lc2P false
  ++ lcTable "item 2 (M1 before 2009, diesel-engined, engine class)" [.diesel] 10000 0 2008 .engineCcm lcE2 lc2D false
def lcF (rules : List VehicleTax) : Family :=
  { name := "5200 Annual circulation licence fee", covers := [.useOfGoods], run := fun _ g _ => vehicleTaxCharges rules g }
/-- the 5200 lines: the 2025 line as it was when the entity has no vehicle -/
def lcNotes (noVeh : List String) (g : CanonGlobal) : List String :=
  if g.vehicles.isEmpty then noVeh else
  vehicleTaxUnknown lcNm lc25 g
  ++ (if g.vehicles.any (fun v => v.kind != "car") then ["5200 circulation licence fee: vehicles other than M1 (motorcycles item 3, goods vehicles, buses) not computed (grade C)"] else [])
  ++ ["5200 circulation licence fee: electric (item 11) and hybrid cars, diesel 2009-2020 below Euro 5, cars before 2009 older than year 19 not computed (C); year = tax year - year of first registration; a used import from 2021 read under item 1B (B)"]
/-- guards: the sum over the rules that compute vehicle `v` in year `y` -/
def lcSum (ts : List VehicleTax) (y : Nat) (v : Vehicle) : Int :=
  (ts.filter (·.computes y v)).foldl (fun a t => a + t.amount y v) 0

def families : List Family := [lcF lc25]

def absent : List Absent :=
  [{ oecd := .other, why := "none of the taxes the TEDB lists for 2025 is levied on a base outside headings 1000-5000: annual circulation tax 5200; gaming and lotteries 5126 (§ 72); duty on documents and transfers 4400 (immovables, property transfers) and 5126 (insurance policies); mobile telephony excise duty 5126; fees for rights of use 5200; motor vehicle registration tax 5200 (§ 83); cement excise 5121" }]

def notes : List String := ["MT 6000 gap pass: not levied (cited, B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  lcNotes [] g


-- 2025 fix guards (builder 5): 1A petrol 2015 145 g/km year 10: 302; 1A diesel Euro 6 120 g/km: 236, Euro 4: none;
-- 1A petrol 2009 160 g/km year 16 (14+): 556; band edge 100 / 101 g/km (2015): 201 / 236; 1B petrol 2022 WLTP 130:
-- 125 (year 3); 1B 126 vs 125 g/km: 125 / 100; autogas 2015 145 g/km: 302 x 0,9 = 271,8 -> 271; item 2 petrol 1 600 cc
-- 2008 (year 17): 218; diesel 2 100 cc 2006 (year 19): 580; petrol 2004 (year 21): none; electric: none
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard lcSum lc25 2025 { kind := "car", fuel := .petrol, co2GKm := 145, firstRegYear := 2015 } == 302
#guard lcSum lc25 2025 { kind := "car", fuel := .diesel, co2GKm := 120, firstRegYear := 2015, euroClass := 6 } == 236
#guard lcSum lc25 2025 { kind := "car", fuel := .diesel, co2GKm := 120, firstRegYear := 2010, euroClass := 4 } == 0
#guard lcSum lc25 2025 { kind := "car", fuel := .petrol, co2GKm := 160, firstRegYear := 2009 } == 556
#guard lcSum lc25 2025 { kind := "car", fuel := .petrol, co2GKm := 100, firstRegYear := 2015 } == 201
#guard lcSum lc25 2025 { kind := "car", fuel := .petrol, co2GKm := 101, firstRegYear := 2015 } == 236
#guard lcSum lc25 2025 { kind := "car", fuel := .petrol, co2GKm := 130, firstRegYear := 2022 } == 125
#guard lcSum lc25 2025 { kind := "car", fuel := .diesel, co2GKm := 125, firstRegYear := 2022 } == 100
#guard lcSum lc25 2025 { kind := "car", fuel := .diesel, co2GKm := 126, firstRegYear := 2022 } == 125
#guard lcSum lc25 2025 { kind := "car", fuel := .lpg, co2GKm := 145, firstRegYear := 2015 } == 271
#guard lcSum lc25 2025 { kind := "car", fuel := .petrol, engineCcm := 1600, firstRegYear := 2008 } == 218
#guard lcSum lc25 2025 { kind := "car", fuel := .diesel, engineCcm := 2100, firstRegYear := 2006 } == 580
#guard lcSum lc25 2025 { kind := "car", fuel := .petrol, engineCcm := 1600, firstRegYear := 2004 } == 0
#guard lcSum lc25 2025 { kind := "car", fuel := .electric, co2GKm := 0, firstRegYear := 2022 } == 0
-- 2026 (.same): one year older: 1A petrol 2015 145 g/km year 11: 330
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard lcSum lc25 2026 { kind := "car", fuel := .petrol, co2GKm := 145, firstRegYear := 2015 } == 330

end MtGlobal.Other

-- B1 statute tests: begin (Cap. 368 Fourth Schedule, consolidated text law/cap368_20261122.pdf; every expected fee is the
-- printed table cell, not the model output; "year" = the Schedule's « calendar year from the year of registration »)
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), petrol-engined, band 1 of 8, years 0-14+: € 100, 100, 100, 100, 100, 125, 138, 151, 166, 183, 201, 221, 244, 268, 295, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 0, firstRegYear := 2015 }) == [100, 100, 100, 100, 100, 125, 138, 151, 166, 183, 201, 221, 244, 268, 295, 295]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 100, firstRegYear := 2015 }) == [100, 100, 100, 100, 100, 125, 138, 151, 166, 183, 201, 221, 244, 268, 295, 295]
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), petrol-engined, band 2 of 8, years 0-14+: € 125, 125, 125, 125, 125, 153, 166, 181, 198, 216, 236, 259, 283, 310, 339, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 101, firstRegYear := 2015 }) == [125, 125, 125, 125, 125, 153, 166, 181, 198, 216, 236, 259, 283, 310, 339, 339]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 130, firstRegYear := 2015 }) == [125, 125, 125, 125, 125, 153, 166, 181, 198, 216, 236, 259, 283, 310, 339, 339]
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), petrol-engined, band 3 of 8, years 0-14+: € 140, 140, 140, 140, 140, 170, 185, 202, 220, 240, 262, 286, 312, 342, 374, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 131, firstRegYear := 2015 }) == [140, 140, 140, 140, 140, 170, 185, 202, 220, 240, 262, 286, 312, 342, 374, 374]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 140, firstRegYear := 2015 }) == [140, 140, 140, 140, 140, 170, 185, 202, 220, 240, 262, 286, 312, 342, 374, 374]
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), petrol-engined, band 4 of 8, years 0-14+: € 160, 160, 160, 160, 160, 195, 213, 232, 253, 276, 302, 330, 361, 395, 433, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 141, firstRegYear := 2015 }) == [160, 160, 160, 160, 160, 195, 213, 232, 253, 276, 302, 330, 361, 395, 433, 433]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 150, firstRegYear := 2015 }) == [160, 160, 160, 160, 160, 195, 213, 232, 253, 276, 302, 330, 361, 395, 433, 433]
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), petrol-engined, band 5 of 8, years 0-14+: € 205, 205, 205, 205, 205, 250, 273, 297, 324, 354, 387, 424, 463, 507, 556, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 151, firstRegYear := 2015 }) == [205, 205, 205, 205, 205, 250, 273, 297, 324, 354, 387, 424, 463, 507, 556, 556]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 180, firstRegYear := 2015 }) == [205, 205, 205, 205, 205, 250, 273, 297, 324, 354, 387, 424, 463, 507, 556, 556]
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), petrol-engined, band 6 of 8, years 0-14+: € 275, 275, 275, 275, 275, 338, 369, 403, 441, 483, 528, 579, 634, 695, 762, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 181, firstRegYear := 2015 }) == [275, 275, 275, 275, 275, 338, 369, 403, 441, 483, 528, 579, 634, 695, 762, 762]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 220, firstRegYear := 2015 }) == [275, 275, 275, 275, 275, 338, 369, 403, 441, 483, 528, 579, 634, 695, 762, 762]
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), petrol-engined, band 7 of 8, years 0-14+: € 375, 375, 375, 375, 375, 463, 506, 554, 607, 666, 730, 800, 878, 963, 1057, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 221, firstRegYear := 2015 }) == [375, 375, 375, 375, 375, 463, 506, 554, 607, 666, 730, 800, 878, 963, 1057, 1057]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 250, firstRegYear := 2015 }) == [375, 375, 375, 375, 375, 463, 506, 554, 607, 666, 730, 800, 878, 963, 1057, 1057]
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), petrol-engined, band 8 of 8, years 0-14+: € 525, 525, 525, 525, 525, 650, 713, 781, 857, 940, 1032, 1125, 1125, 1125, 1125, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 251, firstRegYear := 2015 }) == [525, 525, 525, 525, 525, 650, 713, 781, 857, 940, 1032, 1125, 1125, 1125, 1125, 1125]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .petrol, co2GKm := 400, firstRegYear := 2015 }) == [525, 525, 525, 525, 525, 650, 713, 781, 857, 940, 1032, 1125, 1125, 1125, 1125, 1125]
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), diesel-engined with particulate matters up to 0.005g/km (read as Euro 5-6), band 1 of 8, years 0-14+: € 100, 100, 100, 100, 100, 125, 138, 151, 166, 183, 201, 221, 244, 268, 295, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 0, firstRegYear := 2015, euroClass := 6 }) == [100, 100, 100, 100, 100, 125, 138, 151, 166, 183, 201, 221, 244, 268, 295, 295]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 100, firstRegYear := 2015, euroClass := 6 }) == [100, 100, 100, 100, 100, 125, 138, 151, 166, 183, 201, 221, 244, 268, 295, 295]
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), diesel-engined with particulate matters up to 0.005g/km (read as Euro 5-6), band 2 of 8, years 0-14+: € 125, 125, 125, 125, 125, 153, 166, 181, 198, 216, 236, 259, 283, 310, 339, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 101, firstRegYear := 2015, euroClass := 6 }) == [125, 125, 125, 125, 125, 153, 166, 181, 198, 216, 236, 259, 283, 310, 339, 339]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 130, firstRegYear := 2015, euroClass := 6 }) == [125, 125, 125, 125, 125, 153, 166, 181, 198, 216, 236, 259, 283, 310, 339, 339]
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), diesel-engined with particulate matters up to 0.005g/km (read as Euro 5-6), band 3 of 8, years 0-14+: € 140, 140, 140, 140, 140, 170, 185, 202, 220, 240, 262, 286, 312, 342, 374, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 131, firstRegYear := 2015, euroClass := 6 }) == [140, 140, 140, 140, 140, 170, 185, 202, 220, 240, 262, 286, 312, 342, 374, 374]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 140, firstRegYear := 2015, euroClass := 6 }) == [140, 140, 140, 140, 140, 170, 185, 202, 220, 240, 262, 286, 312, 342, 374, 374]
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), diesel-engined with particulate matters up to 0.005g/km (read as Euro 5-6), band 4 of 8, years 0-14+: € 160, 160, 160, 160, 160, 195, 213, 232, 253, 276, 302, 330, 361, 395, 433, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 141, firstRegYear := 2015, euroClass := 6 }) == [160, 160, 160, 160, 160, 195, 213, 232, 253, 276, 302, 330, 361, 395, 433, 433]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 150, firstRegYear := 2015, euroClass := 6 }) == [160, 160, 160, 160, 160, 195, 213, 232, 253, 276, 302, 330, 361, 395, 433, 433]
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), diesel-engined with particulate matters up to 0.005g/km (read as Euro 5-6), band 5 of 8, years 0-14+: € 205, 205, 205, 205, 205, 250, 273, 297, 324, 354, 387, 424, 463, 507, 556, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 151, firstRegYear := 2015, euroClass := 6 }) == [205, 205, 205, 205, 205, 250, 273, 297, 324, 354, 387, 424, 463, 507, 556, 556]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 180, firstRegYear := 2015, euroClass := 6 }) == [205, 205, 205, 205, 205, 250, 273, 297, 324, 354, 387, 424, 463, 507, 556, 556]
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), diesel-engined with particulate matters up to 0.005g/km (read as Euro 5-6), band 6 of 8, years 0-14+: € 275, 275, 275, 275, 275, 338, 369, 403, 441, 483, 528, 579, 634, 695, 762, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 181, firstRegYear := 2015, euroClass := 6 }) == [275, 275, 275, 275, 275, 338, 369, 403, 441, 483, 528, 579, 634, 695, 762, 762]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 220, firstRegYear := 2015, euroClass := 6 }) == [275, 275, 275, 275, 275, 338, 369, 403, 441, 483, 528, 579, 634, 695, 762, 762]
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), diesel-engined with particulate matters up to 0.005g/km (read as Euro 5-6), band 7 of 8, years 0-14+: € 375, 375, 375, 375, 375, 463, 506, 554, 607, 666, 730, 800, 878, 963, 1057, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 221, firstRegYear := 2015, euroClass := 6 }) == [375, 375, 375, 375, 375, 463, 506, 554, 607, 666, 730, 800, 878, 963, 1057, 1057]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 250, firstRegYear := 2015, euroClass := 6 }) == [375, 375, 375, 375, 375, 463, 506, 554, 607, 666, 730, 800, 878, 963, 1057, 1057]
-- provenance: statute (Cap. 368 Fourth Schedule item 1A (NEDC), diesel-engined with particulate matters up to 0.005g/km (read as Euro 5-6), band 8 of 8, years 0-14+: € 525, 525, 525, 525, 525, 650, 713, 781, 857, 940, 1032, 1125, 1125, 1125, 1125, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 251, firstRegYear := 2015, euroClass := 6 }) == [525, 525, 525, 525, 525, 650, 713, 781, 857, 940, 1032, 1125, 1125, 1125, 1125, 1125]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2015 + i) { kind := "car", fuel := .diesel, co2GKm := 400, firstRegYear := 2015, euroClass := 6 }) == [525, 525, 525, 525, 525, 650, 713, 781, 857, 940, 1032, 1125, 1125, 1125, 1125, 1125]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 1 of 8, years 0-14+: € 100, 100, 100, 100, 100, 125, 138, 151, 166, 183, 201, 221, 244, 268, 295, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 0, firstRegYear := 2021 }) == [100, 100, 100, 100, 100, 125, 138, 151, 166, 183, 201, 221, 244, 268, 295, 295]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 125, firstRegYear := 2021 }) == [100, 100, 100, 100, 100, 125, 138, 151, 166, 183, 201, 221, 244, 268, 295, 295]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 2 of 8, years 0-14+: € 125, 125, 125, 125, 125, 153, 166, 181, 198, 216, 236, 259, 283, 310, 339, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 126, firstRegYear := 2021 }) == [125, 125, 125, 125, 125, 153, 166, 181, 198, 216, 236, 259, 283, 310, 339, 339]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 175, firstRegYear := 2021 }) == [125, 125, 125, 125, 125, 153, 166, 181, 198, 216, 236, 259, 283, 310, 339, 339]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 3 of 8, years 0-14+: € 140, 140, 140, 140, 140, 170, 185, 202, 220, 240, 262, 286, 312, 342, 374, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 176, firstRegYear := 2021 }) == [140, 140, 140, 140, 140, 170, 185, 202, 220, 240, 262, 286, 312, 342, 374, 374]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 200, firstRegYear := 2021 }) == [140, 140, 140, 140, 140, 170, 185, 202, 220, 240, 262, 286, 312, 342, 374, 374]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 4 of 8, years 0-14+: € 160, 160, 160, 160, 160, 195, 213, 232, 253, 276, 302, 330, 361, 395, 433, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 201, firstRegYear := 2021 }) == [160, 160, 160, 160, 160, 195, 213, 232, 253, 276, 302, 330, 361, 395, 433, 433]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 225, firstRegYear := 2021 }) == [160, 160, 160, 160, 160, 195, 213, 232, 253, 276, 302, 330, 361, 395, 433, 433]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 5 of 8, years 0-14+: € 205, 205, 205, 205, 205, 250, 273, 297, 324, 354, 387, 424, 463, 507, 556, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 226, firstRegYear := 2021 }) == [205, 205, 205, 205, 205, 250, 273, 297, 324, 354, 387, 424, 463, 507, 556, 556]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 250, firstRegYear := 2021 }) == [205, 205, 205, 205, 205, 250, 273, 297, 324, 354, 387, 424, 463, 507, 556, 556]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 6 of 8, years 0-14+: € 275, 275, 275, 275, 275, 338, 369, 403, 441, 483, 528, 579, 634, 695, 762, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 251, firstRegYear := 2021 }) == [275, 275, 275, 275, 275, 338, 369, 403, 441, 483, 528, 579, 634, 695, 762, 762]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 275, firstRegYear := 2021 }) == [275, 275, 275, 275, 275, 338, 369, 403, 441, 483, 528, 579, 634, 695, 762, 762]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 7 of 8, years 0-14+: € 375, 375, 375, 375, 375, 463, 506, 554, 607, 666, 730, 800, 878, 963, 1057, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 276, firstRegYear := 2021 }) == [375, 375, 375, 375, 375, 463, 506, 554, 607, 666, 730, 800, 878, 963, 1057, 1057]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 300, firstRegYear := 2021 }) == [375, 375, 375, 375, 375, 463, 506, 554, 607, 666, 730, 800, 878, 963, 1057, 1057]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 8 of 8, years 0-14+: € 525, 525, 525, 525, 525, 650, 713, 781, 857, 940, 1032, 1125, 1125, 1125, 1125, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 301, firstRegYear := 2021 }) == [525, 525, 525, 525, 525, 650, 713, 781, 857, 940, 1032, 1125, 1125, 1125, 1125, 1125]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2021 + i) { kind := "car", fuel := .petrol, co2GKm := 450, firstRegYear := 2021 }) == [525, 525, 525, 525, 525, 650, 713, 781, 857, 940, 1032, 1125, 1125, 1125, 1125, 1125]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 1 of 8, years 0-14+: € 100, 100, 100, 100, 100, 125, 138, 151, 166, 183, 201, 221, 244, 268, 295, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 0, firstRegYear := 2022 }) == [100, 100, 100, 100, 100, 125, 138, 151, 166, 183, 201, 221, 244, 268, 295, 295]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 125, firstRegYear := 2022 }) == [100, 100, 100, 100, 100, 125, 138, 151, 166, 183, 201, 221, 244, 268, 295, 295]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 2 of 8, years 0-14+: € 125, 125, 125, 125, 125, 153, 166, 181, 198, 216, 236, 259, 283, 310, 339, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 126, firstRegYear := 2022 }) == [125, 125, 125, 125, 125, 153, 166, 181, 198, 216, 236, 259, 283, 310, 339, 339]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 175, firstRegYear := 2022 }) == [125, 125, 125, 125, 125, 153, 166, 181, 198, 216, 236, 259, 283, 310, 339, 339]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 3 of 8, years 0-14+: € 140, 140, 140, 140, 140, 170, 185, 202, 220, 240, 262, 286, 312, 342, 374, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 176, firstRegYear := 2022 }) == [140, 140, 140, 140, 140, 170, 185, 202, 220, 240, 262, 286, 312, 342, 374, 374]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 200, firstRegYear := 2022 }) == [140, 140, 140, 140, 140, 170, 185, 202, 220, 240, 262, 286, 312, 342, 374, 374]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 4 of 8, years 0-14+: € 160, 160, 160, 160, 160, 195, 213, 232, 253, 276, 302, 330, 361, 395, 433, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 201, firstRegYear := 2022 }) == [160, 160, 160, 160, 160, 195, 213, 232, 253, 276, 302, 330, 361, 395, 433, 433]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 225, firstRegYear := 2022 }) == [160, 160, 160, 160, 160, 195, 213, 232, 253, 276, 302, 330, 361, 395, 433, 433]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 5 of 8, years 0-14+: € 205, 205, 205, 205, 205, 250, 273, 297, 324, 354, 387, 424, 463, 507, 556, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 226, firstRegYear := 2022 }) == [205, 205, 205, 205, 205, 250, 273, 297, 324, 354, 387, 424, 463, 507, 556, 556]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 250, firstRegYear := 2022 }) == [205, 205, 205, 205, 205, 250, 273, 297, 324, 354, 387, 424, 463, 507, 556, 556]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 6 of 8, years 0-14+: € 275, 275, 275, 275, 275, 338, 369, 403, 441, 483, 528, 579, 634, 695, 762, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 251, firstRegYear := 2022 }) == [275, 275, 275, 275, 275, 338, 369, 403, 441, 483, 528, 579, 634, 695, 762, 762]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 275, firstRegYear := 2022 }) == [275, 275, 275, 275, 275, 338, 369, 403, 441, 483, 528, 579, 634, 695, 762, 762]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 7 of 8, years 0-14+: € 375, 375, 375, 375, 375, 463, 506, 554, 607, 666, 730, 800, 878, 963, 1057, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 276, firstRegYear := 2022 }) == [375, 375, 375, 375, 375, 463, 506, 554, 607, 666, 730, 800, 878, 963, 1057, 1057]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 300, firstRegYear := 2022 }) == [375, 375, 375, 375, 375, 463, 506, 554, 607, 666, 730, 800, 878, 963, 1057, 1057]
-- provenance: statute (Cap. 368 Fourth Schedule item 1B (WLTP), petrol and diesel engines, band 8 of 8, years 0-14+: € 525, 525, 525, 525, 525, 650, 713, 781, 857, 940, 1032, 1125, 1125, 1125, 1125, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 301, firstRegYear := 2022 }) == [525, 525, 525, 525, 525, 650, 713, 781, 857, 940, 1032, 1125, 1125, 1125, 1125, 1125]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2022 + i) { kind := "car", fuel := .diesel, co2GKm := 450, firstRegYear := 2022 }) == [525, 525, 525, 525, 525, 650, 713, 781, 857, 940, 1032, 1125, 1125, 1125, 1125, 1125]
-- provenance: statute (Cap. 368 Fourth Schedule item 2 (before 2009), petrol-engined, engine class, band 1 of 6, years 0-19: € 90, 90, 90, 90, 90, 90, 90, 101, 102, 103, 104, 106, 107, 108, 110, 111, 113, 114, 116, 117, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2000 + i) { kind := "car", fuel := .petrol, engineCcm := 0, firstRegYear := 2000 }) == [90, 90, 90, 90, 90, 90, 90, 101, 102, 103, 104, 106, 107, 108, 110, 111, 113, 114, 116, 117]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2000 + i) { kind := "car", fuel := .petrol, engineCcm := 1300, firstRegYear := 2000 }) == [90, 90, 90, 90, 90, 90, 90, 101, 102, 103, 104, 106, 107, 108, 110, 111, 113, 114, 116, 117]
-- provenance: statute (Cap. 368 Fourth Schedule item 2 (before 2009), petrol-engined, engine class, band 2 of 6, years 0-19: € 120, 120, 120, 120, 120, 120, 120, 134, 136, 137, 139, 141, 143, 145, 147, 148, 150, 152, 154, 156, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2000 + i) { kind := "car", fuel := .petrol, engineCcm := 1301, firstRegYear := 2000 }) == [120, 120, 120, 120, 120, 120, 120, 134, 136, 137, 139, 141, 143, 145, 147, 148, 150, 152, 154, 156]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2000 + i) { kind := "car", fuel := .petrol, engineCcm := 1449, firstRegYear := 2000 }) == [120, 120, 120, 120, 120, 120, 120, 134, 136, 137, 139, 141, 143, 145, 147, 148, 150, 152, 154, 156]
-- provenance: statute (Cap. 368 Fourth Schedule item 2 (before 2009), petrol-engined, engine class, band 3 of 6, years 0-19: € 135, 135, 135, 135, 135, 135, 135, 151, 154, 158, 161, 165, 168, 172, 176, 180, 184, 188, 192, 196, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2000 + i) { kind := "car", fuel := .petrol, engineCcm := 1450, firstRegYear := 2000 }) == [135, 135, 135, 135, 135, 135, 135, 151, 154, 158, 161, 165, 168, 172, 176, 180, 184, 188, 192, 196]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2000 + i) { kind := "car", fuel := .petrol, engineCcm := 1500, firstRegYear := 2000 }) == [135, 135, 135, 135, 135, 135, 135, 151, 154, 158, 161, 165, 168, 172, 176, 180, 184, 188, 192, 196]
-- provenance: statute (Cap. 368 Fourth Schedule item 2 (before 2009), petrol-engined, engine class, band 4 of 6, years 0-19: € 145, 145, 145, 145, 145, 145, 145, 162, 167, 172, 177, 182, 187, 193, 199, 205, 211, 218, 225, 232, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2000 + i) { kind := "car", fuel := .petrol, engineCcm := 1501, firstRegYear := 2000 }) == [145, 145, 145, 145, 145, 145, 145, 162, 167, 172, 177, 182, 187, 193, 199, 205, 211, 218, 225, 232]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2000 + i) { kind := "car", fuel := .petrol, engineCcm := 1800, firstRegYear := 2000 }) == [145, 145, 145, 145, 145, 145, 145, 162, 167, 172, 177, 182, 187, 193, 199, 205, 211, 218, 225, 232]
-- provenance: statute (Cap. 368 Fourth Schedule item 2 (before 2009), petrol-engined, engine class, band 5 of 6, years 0-19: € 225, 225, 225, 225, 225, 225, 225, 253, 256, 260, 263, 267, 271, 274, 278, 282, 286, 290, 294, 298, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2000 + i) { kind := "car", fuel := .petrol, engineCcm := 1801, firstRegYear := 2000 }) == [225, 225, 225, 225, 225, 225, 225, 253, 256, 260, 263, 267, 271, 274, 278, 282, 286, 290, 294, 298]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2000 + i) { kind := "car", fuel := .petrol, engineCcm := 2000, firstRegYear := 2000 }) == [225, 225, 225, 225, 225, 225, 225, 253, 256, 260, 263, 267, 271, 274, 278, 282, 286, 290, 294, 298]
-- provenance: statute (Cap. 368 Fourth Schedule item 2 (before 2009), petrol-engined, engine class, band 6 of 6, years 0-19: € 395, 395, 395, 395, 395, 395, 395, 447, 453, 460, 466, 473, 479, 486, 493, 500, 507, 515, 522, 529, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2000 + i) { kind := "car", fuel := .petrol, engineCcm := 2001, firstRegYear := 2000 }) == [395, 395, 395, 395, 395, 395, 395, 447, 453, 460, 466, 473, 479, 486, 493, 500, 507, 515, 522, 529]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2000 + i) { kind := "car", fuel := .petrol, engineCcm := 2150, firstRegYear := 2000 }) == [395, 395, 395, 395, 395, 395, 395, 447, 453, 460, 466, 473, 479, 486, 493, 500, 507, 515, 522, 529]
-- provenance: statute (Cap. 368 Fourth Schedule item 2 (before 2009), diesel-engined, engine class, band 1 of 6, years 0-19: € 98, 98, 98, 98, 98, 98, 98, 109, 110, 112, 113, 115, 116, 118, 119, 121, 123, 124, 126, 127, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2001 + i) { kind := "car", fuel := .diesel, engineCcm := 0, firstRegYear := 2001 }) == [98, 98, 98, 98, 98, 98, 98, 109, 110, 112, 113, 115, 116, 118, 119, 121, 123, 124, 126, 127]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2001 + i) { kind := "car", fuel := .diesel, engineCcm := 1300, firstRegYear := 2001 }) == [98, 98, 98, 98, 98, 98, 98, 109, 110, 112, 113, 115, 116, 118, 119, 121, 123, 124, 126, 127]
-- provenance: statute (Cap. 368 Fourth Schedule item 2 (before 2009), diesel-engined, engine class, band 2 of 6, years 0-19: € 130, 130, 130, 130, 130, 130, 130, 145, 147, 149, 151, 155, 155, 157, 159, 161, 163, 166, 168, 170, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2001 + i) { kind := "car", fuel := .diesel, engineCcm := 1301, firstRegYear := 2001 }) == [130, 130, 130, 130, 130, 130, 130, 145, 147, 149, 151, 155, 155, 157, 159, 161, 163, 166, 168, 170]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2001 + i) { kind := "car", fuel := .diesel, engineCcm := 1449, firstRegYear := 2001 }) == [130, 130, 130, 130, 130, 130, 130, 145, 147, 149, 151, 155, 155, 157, 159, 161, 163, 166, 168, 170]
-- provenance: statute (Cap. 368 Fourth Schedule item 2 (before 2009), diesel-engined, engine class, band 3 of 6, years 0-19: € 147, 147, 147, 147, 147, 147, 147, 164, 168, 172, 175, 179, 183, 187, 191, 196, 200, 205, 209, 214, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2001 + i) { kind := "car", fuel := .diesel, engineCcm := 1450, firstRegYear := 2001 }) == [147, 147, 147, 147, 147, 147, 147, 164, 168, 172, 175, 179, 183, 187, 191, 196, 200, 205, 209, 214]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2001 + i) { kind := "car", fuel := .diesel, engineCcm := 1500, firstRegYear := 2001 }) == [147, 147, 147, 147, 147, 147, 147, 164, 168, 172, 175, 179, 183, 187, 191, 196, 200, 205, 209, 214]
-- provenance: statute (Cap. 368 Fourth Schedule item 2 (before 2009), diesel-engined, engine class, band 4 of 6, years 0-19: € 157, 157, 157, 157, 157, 157, 157, 175, 181, 186, 192, 198, 204, 210, 216, 223, 230, 237, 245, 252, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2001 + i) { kind := "car", fuel := .diesel, engineCcm := 1501, firstRegYear := 2001 }) == [157, 157, 157, 157, 157, 157, 157, 175, 181, 186, 192, 198, 204, 210, 216, 223, 230, 237, 245, 252]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2001 + i) { kind := "car", fuel := .diesel, engineCcm := 1800, firstRegYear := 2001 }) == [157, 157, 157, 157, 157, 157, 157, 175, 181, 186, 192, 198, 204, 210, 216, 223, 230, 237, 245, 252]
-- provenance: statute (Cap. 368 Fourth Schedule item 2 (before 2009), diesel-engined, engine class, band 5 of 6, years 0-19: € 245, 245, 245, 245, 245, 245, 245, 276, 280, 283, 287, 291, 295, 299, 303, 308, 312, 316, 320, 325, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2001 + i) { kind := "car", fuel := .diesel, engineCcm := 1801, firstRegYear := 2001 }) == [245, 245, 245, 245, 245, 245, 245, 276, 280, 283, 287, 291, 295, 299, 303, 308, 312, 316, 320, 325]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2001 + i) { kind := "car", fuel := .diesel, engineCcm := 2000, firstRegYear := 2001 }) == [245, 245, 245, 245, 245, 245, 245, 276, 280, 283, 287, 291, 295, 299, 303, 308, 312, 316, 320, 325]
-- provenance: statute (Cap. 368 Fourth Schedule item 2 (before 2009), diesel-engined, engine class, band 6 of 6, years 0-19: € 432, 432, 432, 432, 432, 432, 432, 489, 496, 503, 510, 517, 525, 532, 540, 548, 556, 563, 572, 580, quoted)
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2001 + i) { kind := "car", fuel := .diesel, engineCcm := 2001, firstRegYear := 2001 }) == [432, 432, 432, 432, 432, 432, 432, 489, 496, 503, 510, 517, 525, 532, 540, 548, 556, 563, 572, 580]
#guard ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map fun i => MtGlobal.Other.lcSum MtGlobal.Other.lc25 (2001 + i) { kind := "car", fuel := .diesel, engineCcm := 2150, firstRegYear := 2001 }) == [432, 432, 432, 432, 432, 432, 432, 489, 496, 503, 510, 517, 525, 532, 540, 548, 556, 563, 572, 580]
-- provenance: statute (Cap. 368 Fourth Schedule, after items 1A, 1B and 2: « Where a vehicle has been converted to run on autogas, the annual circulation licence fee shall be automatically reduced by ten percent (10%) »: 100 -> 90, 160 -> 144 (1A, year 0), 125 -> 112,5 not used; item 2 class 1 year 0: 90 -> 81, quoted)
#guard MtGlobal.Other.lcSum MtGlobal.Other.lc25 2015 { kind := "car", fuel := .lpg, co2GKm := 100, firstRegYear := 2015 } == 90
#guard MtGlobal.Other.lcSum MtGlobal.Other.lc25 2015 { kind := "car", fuel := .lpg, co2GKm := 150, firstRegYear := 2015 } == 144
#guard MtGlobal.Other.lcSum MtGlobal.Other.lc25 2021 { kind := "car", fuel := .lpg, co2GKm := 125, firstRegYear := 2021 } == 90
#guard MtGlobal.Other.lcSum MtGlobal.Other.lc25 2000 { kind := "car", fuel := .lpg, engineCcm := 1300, firstRegYear := 2000 } == 81
-- B1 statute tests: end
