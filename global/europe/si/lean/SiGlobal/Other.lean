import SiGlobal.Pit
import TaxKernel.Global2

/-!
# SI 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes (none recorded by the registry): tried registry row: no other notable tax; no provision read; would unlock: a statement in the statute or the tax authority's list of taxes for 2025

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: minor: no other national tax recorded by the registry; to confirm against the country's list of taxes

* **6000 not levied (cited, gap pass, grade B)**: European Commission TEDB, SI: list of the taxes in force on 1.7.2025 (types other direct and other indirect; taxIds 812, 6880, 536, 537, 543, 545, 714, 811, 813, 814, 3741) read against the OECD Revenue Statistics Interpretative Guide (Revenue Statistics 2021 edition, Internet Archive 2022-12-15, `tools/in_gap/oecd_interpretative_guide_wb20221215.pdf`) § 85 (6000: taxes on bases other than those of headings 1000-5000): none of the taxes the TEDB lists for 2025 is levied on a base outside headings 1000-5000: annual motor vehicle fee and motor vehicles tax 5200; tax on banks' balance sheets 5126 (§ 73); insurance contracts tax and financial services tax 5126; gaming tax and gambling concessions 5126 / 5200; real property transaction tax 4400; CO2 tax 5121; charge for the use of building land 4100; environmental charges (landfill, waste water, waste equipment) 5128 / 5200 (TEDB searches for the situation on 1.7.2025 (held as `tools/in_gap/tedb/search_*`))
-/

namespace SiGlobal.Other
open TaxKernel TaxKernel.Global

/-! 2025 fix (builder 5, research c2025/si.json entry 7): letna dajatev za uporabo vozil v cestnem prometu, ZDajMV
(Uradni list RS 54/17) 6.-8. člen and the Uredba (Uradni list RS 23/18, 52/24; NPB 1 in use from 1.1.2025), 2. člen: a
day's share times the days held (a whole year = 365 days; the amounts below are the day's shares x 365, to the euro):
* (2) 2.: M1 by engine cm3: up to 1 350 62, to 1 800 96, to 2 500 153, to 3 000 282, to 4 000 452, above 565 EUR;
* (2) 1.: motorcycles by cm3: up to 125 13, to 500 21, to 1 000 29, above 33 EUR;
* (7): only an electric motor (a fuel-cell car read as such, B): M1 by the largest permitted mass up to 1 750 kg 43,40
  (to the euro: 43), above 62; motorcycles up to 440 kg 9,10 (9), above 13 EUR.
Not modelled (C): N1 and other categories with the 3.-4. člen Euro adjustments, 5. člen air suspension, ZDajMV 9. člen
exemptions, the 5 EUR minimum of 2. člen (1) for a short holding. -/
def dvNm : String := "Letna dajatev za uporabo vozil v cestnem prometu"
def dvIce : List VehicleFuel := [.petrol, .diesel, .lpg, .cng, .hybrid, .pluginHybrid, .other]
def dvBand (kind : String) (fuels : List VehicleFuel) (a : VehicleAttr) (lo hi amt : Int) (st : String) : VehicleTax :=
  { name := dvNm, kinds := [kind], fuels := fuels, «when» := [(a, lo, hi)], fixed := amt, proRataDays := true,
    statute := s!"Uredba o letni dajatvi za uporabo vozil v cestnem prometu (UL RS 23/18, 52/24) 2. člen {st}: {amt} EUR a year (the day's share x 365)" }
def dv25 : List VehicleTax :=
  [dvBand "car" dvIce .engineCcm (-1) 1350 62 "(2) 2. (M1, up to 1 350 cm3)",
   dvBand "car" dvIce .engineCcm 1350 1800 96 "(2) 2. (M1, 1 351-1 800 cm3)",
   dvBand "car" dvIce .engineCcm 1800 2500 153 "(2) 2. (M1, 1 801-2 500 cm3)",
   dvBand "car" dvIce .engineCcm 2500 3000 282 "(2) 2. (M1, 2 501-3 000 cm3)",
   dvBand "car" dvIce .engineCcm 3000 4000 452 "(2) 2. (M1, 3 001-4 000 cm3)",
   dvBand "car" dvIce .engineCcm 4000 VehicleTax.noBound 565 "(2) 2. (M1, above 4 000 cm3)",
   dvBand "motorcycle" dvIce .engineCcm (-1) 125 13 "(2) 1. (motorcycle, up to 125 cm3)",
   dvBand "motorcycle" dvIce .engineCcm 125 500 21 "(2) 1. (motorcycle, 126-500 cm3)",
   dvBand "motorcycle" dvIce .engineCcm 500 1000 29 "(2) 1. (motorcycle, 501-1 000 cm3)",
   dvBand "motorcycle" dvIce .engineCcm 1000 VehicleTax.noBound 33 "(2) 1. (motorcycle, above 1 000 cm3)",
   dvBand "car" [.electric, .hydrogen] .massKg (-1) 1750 43 "(7) (electric M1, largest permitted mass up to 1 750 kg: 43,40, to the euro)",
   dvBand "car" [.electric, .hydrogen] .massKg 1750 VehicleTax.noBound 62 "(7) (electric M1, above 1 750 kg)",
   dvBand "motorcycle" [.electric, .hydrogen] .massKg (-1) 440 9 "(7) (electric motorcycle, up to 440 kg: 9,10, to the euro)",
   dvBand "motorcycle" [.electric, .hydrogen] .massKg 440 VehicleTax.noBound 13 "(7) (electric motorcycle, above 440 kg)"]
def dvF (rules : List VehicleTax) : Family :=
  { name := "5200 Letna dajatev za uporabo vozil v cestnem prometu", covers := [.useOfGoods], run := fun _ g _ => vehicleTaxCharges rules g }
/-- the 5200 lines: the 2025 line as it was when the entity has no vehicle -/
def dvNotes (noVeh : List String) (g : CanonGlobal) : List String :=
  if g.vehicles.isEmpty then noVeh else
  vehicleTaxUnknown dvNm dv25 g
  ++ (if g.vehicles.any (fun v => v.kind != "car" && v.kind != "motorcycle") then ["5200 letna dajatev: vehicles other than M1 and motorcycles (N1, buses, lorries, trailers; Euro adjustments of 3.-4. člen) not computed (grade C)"] else [])
  ++ ["5200 letna dajatev: ZDajMV 9. člen exemptions and the 5 EUR minimum for a short holding not applied; electric amounts to the euro (B)"]
/-- guards: the sum over the rules that compute vehicle `v` in year `y` -/
def dvSum (ts : List VehicleTax) (y : Nat) (v : Vehicle) : Int :=
  (ts.filter (·.computes y v)).foldl (fun a t => a + t.amount y v) 0

def families : List Family := [dvF dv25]

def absent : List Absent :=
  [{ oecd := .other, why := "none of the taxes the TEDB lists for 2025 is levied on a base outside headings 1000-5000: annual motor vehicle fee and motor vehicles tax 5200; tax on banks' balance sheets 5126 (§ 73); insurance contracts tax and financial services tax 5126; gaming tax and gambling concessions 5126 / 5200; real property transaction tax 4400; CO2 tax 5121; charge for the use of building land 4100; environmental charges (landfill, waste water, waste equipment) 5128 / 5200" }]

def notes : List String := ["SI 6000 gap pass: not levied (cited, B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  dvNotes [] g


-- 2025 fix guards (builder 5): petrol car 1 350 cm3: 62, 1 400: 96, 2 000: 153, 4 500: 565; diesel 3 000: 282;
-- electric car 1 700 kg: 43, 2 000 kg: 62; motorcycle 600 cm3: 29; electric motorcycle 300 kg: 9; van: none
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dvSum dv25 2025 { kind := "car", fuel := .petrol, engineCcm := 1350 } == 62
#guard dvSum dv25 2025 { kind := "car", fuel := .petrol, engineCcm := 1400 } == 96
#guard dvSum dv25 2025 { kind := "car", fuel := .petrol, engineCcm := 2000 } == 153
#guard dvSum dv25 2025 { kind := "car", fuel := .diesel, engineCcm := 3000 } == 282
#guard dvSum dv25 2025 { kind := "car", fuel := .petrol, engineCcm := 4500 } == 565
#guard dvSum dv25 2025 { kind := "car", fuel := .electric, massKg := 1700 } == 43
#guard dvSum dv25 2025 { kind := "car", fuel := .electric, massKg := 2000 } == 62
#guard dvSum dv25 2025 { kind := "motorcycle", fuel := .petrol, engineCcm := 600 } == 29
#guard dvSum dv25 2025 { kind := "motorcycle", fuel := .electric, massKg := 300 } == 9
#guard dvSum dv25 2025 { kind := "van", fuel := .diesel, engineCcm := 2000 } == 0
-- 2026 (.same): the same amounts in 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dvSum dv25 2026 { kind := "car", fuel := .petrol, engineCcm := 1400 } == 96

end SiGlobal.Other
