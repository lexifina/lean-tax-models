import EeGlobal.Pit
import TaxKernel.Global2

/-!
# EE 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes (none recorded by the registry): tried registry row: no other notable tax; no provision read; would unlock: a statement in the statute or the tax authority's list of taxes for 2025

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: minor: no other national tax recorded by the registry; to confirm against the country's list of taxes

* **6000 not levied (cited, gap pass, grade B)**: European Commission TEDB, EE: list of the taxes in force on 1.7.2025 (types other direct and other indirect; taxIds 207, 208, 762) read against the OECD Revenue Statistics Interpretative Guide (Revenue Statistics 2021 edition, Internet Archive 2022-12-15, `tools/in_gap/oecd_interpretative_guide_wb20221215.pdf`) § 85 (6000: taxes on bases other than those of headings 1000-5000): none of the taxes the TEDB lists for 2025 is levied on a base outside headings 1000-5000: gambling tax 5126 (§ 72); land tax 4100; pollution charge 5200 (TEDB searches for the situation on 1.7.2025 (held as `tools/in_gap/tedb/search_*`))
-/

namespace EeGlobal.Other
open TaxKernel TaxKernel.Global

/-! 2025 fix (builder 5, research c2025/ee.json entry 6): mootorsõidukimaks (Mootorsõidukimaksu seadus, RT texts in force
15.11-31.12.2025 and 2026; RT I, 14.11.2025, 20 applies parts from 1.1.2025), annual, every owner:
* § 12 M1 (car): base 50 EUR; CO2 (WLTP g/km) 3 EUR a gram for 118-150, 3,5 for 151-200, 4 from 201; mass part 0,40 EUR a
  kg above 2 000 kg (plug-in hybrid 2 200), at most 400; fully electric: base + 0,40 a kg above 2 400 kg, at most 440.
* § 13 N1 (van): base 50 (fully electric 30); CO2 3 / 3,5 / 4 EUR a gram for 205-250 / 251-300 / 301+; plug-in hybrid:
  base only.
* § 14: the tax less the base part x 0,92 from 5 years after first registration ... 0,10 from 15, 0 from 20 (age read as
  calendar years since the year of first registration: B); the mass cap is applied by the kernel after the factor.
* § 11 L category (motorcycle): flat by cm3, up to 10 years 30-90 EUR, 10 to 20 years 30-75 EUR.
Not modelled (C): no CO2 value (the § 12 (5) / § 13 reference formula), NEDC values (x 1,21 / 1,30), § 15 exemptions,
N1 above 0,20 kW per kg of payload, hydrogen cars beyond the base. -/
def mvtNm : String := "Mootorsõidukimaks"
def mvtAge : List (Int × Int) := [(5, 9200), (6, 8400), (7, 7500), (8, 6700), (9, 5900), (10, 5100), (11, 4300), (12, 3500), (13, 2600), (14, 1800), (15, 1000), (20, 0)]
def iceF : List VehicleFuel := [.petrol, .diesel, .lpg, .cng, .other, .hybrid]
def mcyc (alo ahi clo chi amt : Int) : VehicleTax :=
  { name := mvtNm, kinds := ["motorcycle"], «when» := [(.age, alo, ahi), (.engineCcm, clo, chi)], fixed := amt,
    statute := s!"Mootorsõidukimaksu seadus § 11: L category, {amt} EUR" }
def mvt25 : List VehicleTax :=
  [{ name := mvtNm, kinds := ["car"], fixed := 50, statute := "Mootorsõidukimaksu seadus § 12 (1): M1 base part 50 EUR" },
   { name := mvtNm, kinds := ["car"], fuels := iceF ++ [.pluginHybrid], parts := [(.co2GKm, { steps := [(117, 300), (150, 350), (200, 400)], den := 100 })], ageFactors := mvtAge,
     statute := "Mootorsõidukimaksu seadus § 12 (2), § 14: M1 CO2 part 3 / 3,5 / 4 EUR a gram (118-150 / 151-200 / 201+ g/km WLTP) x age factor" },
   { name := mvtNm, kinds := ["car"], fuels := iceF, parts := [(.massKg, { steps := [(2000, 40), (3000, 0)], den := 100 })], maxAmount := 400, ageFactors := mvtAge, -- § 12 (1) 3): « kuid mitte rohkem kui 400 eurot » caps the mass part itself (1 000 kg x 0,40), before the § 14 factor
     statute := "Mootorsõidukimaksu seadus § 12 (3), § 14: M1 mass part 0,40 EUR a kg above 2 000 kg, at most 400, x age factor" },
   { name := mvtNm, kinds := ["car"], fuels := [.pluginHybrid], parts := [(.massKg, { steps := [(2200, 40), (3200, 0)], den := 100 })], maxAmount := 400, ageFactors := mvtAge,
     statute := "Mootorsõidukimaksu seadus § 12 (3), § 14: M1 plug-in hybrid mass part 0,40 EUR a kg above 2 200 kg, at most 400, x age factor" },
   { name := mvtNm, kinds := ["car"], fuels := [.electric], parts := [(.massKg, { steps := [(2400, 40), (3500, 0)], den := 100 })], maxAmount := 440, ageFactors := mvtAge, -- § 12: 440 euro cap of the mass part (1 100 kg x 0,40), then § 14 (2) multiplies the rate less the base part
     statute := "Mootorsõidukimaksu seadus § 12 (4), § 14: fully electric M1 mass part 0,40 EUR a kg above 2 400 kg, at most 440, x age factor" },
   { name := mvtNm, kinds := ["van"], fuels := iceF ++ [.pluginHybrid], fixed := 50, statute := "Mootorsõidukimaksu seadus § 13 (1): N1 base part 50 EUR" },
   { name := mvtNm, kinds := ["van"], fuels := [.electric], fixed := 30, statute := "Mootorsõidukimaksu seadus § 13: fully electric N1, base part 30 EUR" },
   { name := mvtNm, kinds := ["van"], fuels := iceF, parts := [(.co2GKm, { steps := [(204, 300), (250, 350), (300, 400)], den := 100 })], ageFactors := mvtAge,
     statute := "Mootorsõidukimaksu seadus § 13 (2), § 14: N1 CO2 part 3 / 3,5 / 4 EUR a gram (205-250 / 251-300 / 301+ g/km WLTP) x age factor" },
   mcyc (-1) 10 50 125 30, mcyc (-1) 10 125 500 45, mcyc (-1) 10 500 1000 60, mcyc (-1) 10 1000 1500 75, mcyc (-1) 10 1500 VehicleTax.noBound 90,
   mcyc 10 20 125 500 30, mcyc 10 20 500 1000 45, mcyc 10 20 1000 1500 60, mcyc 10 20 1500 VehicleTax.noBound 75]
def mvtF (rules : List VehicleTax) (prep : CanonGlobal → CanonGlobal) : Family :=
  { name := "5200 Mootorsõidukimaks", covers := [.useOfGoods], run := fun _ g _ => vehicleTaxCharges rules (prep g) }
def mvtNotes (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown mvtNm mvt25 g).isEmpty then ["5200 mootorsõidukimaks: a vehicle lacks its CO2 (WLTP), mass, fuel or first registration: that part is not computed (grade C; the § 12 (5) / § 13 reference formula is not modelled)"] else [])
  ++ (if !g.vehicles.isEmpty then ["5200 mootorsõidukimaks: age factor (§ 14) read by calendar years since the year of first registration (B); § 15 exemptions (disabled persons, large families) and NEDC conversions not applied"] else [])
/-- guards: the sum over the rules of `ts` that compute vehicle `v` in year `y` -/
def mvtSum (ts : List VehicleTax) (y : Nat) (v : Vehicle) : Int :=
  (ts.filter (·.computes y v)).foldl (fun a t => a + t.amount y v) 0

def families : List Family := [mvtF mvt25 id]

def absent : List Absent :=
  [{ oecd := .other, why := "none of the taxes the TEDB lists for 2025 is levied on a base outside headings 1000-5000: gambling tax 5126 (§ 72); land tax 4100; pollution charge 5200" }]

def notes : List String := ["EE 6000 gap pass: not levied (cited, B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  mvtNotes g


-- 2025 fix guards (builder 5): petrol car 160 g/km, 1 500 kg, 2 years: 50 + 33 x 3 + 10 x 3,5 = 184; 156 g/km, 2 300 kg,
-- 15 years (x 0,10): 50 + (99 + 21 = 120) x 0,10 + 120 x 0,10 = 74; electric 3 600 kg new: 50 + min(480, 440) = 490;
-- diesel van 260 g/km: 50 + 46 x 3 + 10 x 3,5 = 223; motorcycle 600 cm3, 3 years: 60; car 20 years: base only
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mvtSum mvt25 2025 { kind := "car", fuel := .petrol, co2GKm := 160, massKg := 1500, firstRegYear := 2023 } == 184
#guard mvtSum mvt25 2025 { kind := "car", fuel := .petrol, co2GKm := 156, massKg := 2300, firstRegYear := 2010 } == 74
#guard mvtSum mvt25 2025 { kind := "car", fuel := .electric, massKg := 3600, firstRegYear := 2024 } == 490
#guard mvtSum mvt25 2025 { kind := "van", fuel := .diesel, co2GKm := 260, firstRegYear := 2023 } == 223
#guard mvtSum mvt25 2025 { kind := "motorcycle", fuel := .petrol, engineCcm := 600, firstRegYear := 2022 } == 60
#guard mvtSum mvt25 2025 { kind := "car", fuel := .diesel, co2GKm := 200, massKg := 1800, firstRegYear := 2005 } == 50

end EeGlobal.Other
