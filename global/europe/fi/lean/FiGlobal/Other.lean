import FiGlobal.Pit
import TaxKernel.Global2
import FiGlobal.TableAnchorsAutovero

/-!
# FI 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes (none recorded by the registry): tried registry row: no other notable tax; no provision read; would unlock: a statement in the statute or the tax authority's list of taxes for 2025

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: minor: no other national tax recorded by the registry; to confirm against the country's list of taxes

* **6000 not levied (cited, gap pass, grade B)**: European Commission TEDB, FI: list of the taxes in force on 1.7.2025 (types other direct and other indirect; taxIds 241, 242, 262, 623, 625, 2901, 246, 251, 252, 253, 264, 621, 2001, 5066) read against the OECD Revenue Statistics Interpretative Guide (Revenue Statistics 2021 edition, Internet Archive 2022-12-15, `tools/in_gap/oecd_interpretative_guide_wb20221215.pdf`) § 85 (6000: taxes on bases other than those of headings 1000-5000): none of the taxes the TEDB lists for 2025 is levied on a base outside headings 1000-5000: gift and inheritance taxes 4300; real property tax 4100; non-residents' income and interest withholding 1100 / 1200; public broadcasting tax 1100 (levied on taxable income); beverage-package, soft-drink and waste taxes 5128; insurance premium tax 5126; car registration tax 5200 (§ 83); transfer tax 4400; vehicle tax 5200; pharmacy tax 5126 (§ 72) (TEDB searches for the situation on 1.7.2025 (held as `tools/in_gap/tedb/search_*`))


## 6000 Kirkollisvero (evankelis-luterilainen ja ortodoksinen kirkko): not a tax (OECD guide § 6) (gap pass, grade C)
Source: Tuloverolaki (1535/1992) 124 § (deductions shared among municipal tax, health-care contribution and church tax, `fi/law/tvl_wb20250703.txt`); Statistics Finland, Taxes and tax-like payments: documentation of statistics (stat.fi/en/statistics/documentation/vermak, fetched 2026-11-22, `fi/law/statfi_vermak_doc.html`).
* OECD Revenue Statistics Interpretative Guide (Revenue Statistics 2021 edition, Internet Archive 2022-12-15, `tools/in_gap/oecd_interpretative_guide_wb20221215.pdf`) § 6: church taxes are included only in countries where the church forms part of general government; levies paid to non-government bodies are excluded even where compulsory, unless the government is more than an agent
* not a tax (OECD guide § 6, as decided for the Nordic church taxes): levied by the parishes, collected by Verohallinto with the municipal tax; the 1.x model charges it only with `churchRateBp` (default 0). The OECD Revenue Statistics table for Finland (DSD_REV_OECD@DF_REVFIN, `tools/in_gap2/oecd/FIN.csv`) has one church line, 1210 Church tax, at 0 in 2021-2024, and its 1100 lines (communal tax, tax on income, final withholding tax on interest) name no church tax: the individuals' church tax is outside the general-government figures

* **6000: absence withdrawn (gap pass 2)**: gap pass 2: the cited absence of the gap pass (TEDB list read against the guide) is withdrawn: OECD Revenue Statistics detailed table (sdmx.oecd.org, OECD.CTP.TPS DSD_REV_OECD@DF_REVFIN v2.0, fetched 2026-11-22 with a plain research user-agent, copy `tools/in_gap2/oecd/FIN.csv`, SHA256SUMS; general government S13; 2025 not yet published) books revenue under heading 6000: 6200 total 108, 87, 79, 103 million EUR in 2021-2024 (unnamed); the national taxes behind it not read
-/

namespace FiGlobal.Other
open TaxKernel TaxKernel.Global



/-! 2025 fix (builder 5, research c2025/fi.json entry 6): ajoneuvovero, käyttövoimavero (Ajoneuvoverolaki 1281/2003
11 §, finland-law commit 1eebc1452997, text in force 1.1.2025), a day's tax per started 100 kg of kokonaismassa (read
from the vehicle's massKg), for a vehicle driven by anything other than motor petrol; a whole year = 365 days, by days held:
* 11 § 1 mom. 1 kohta: henkilöauto (M1) 5,5 c (diesel, LPG, hydrogen);
* 2 kohta: electric 1,9 c; electricity and petrol 0,95 c (a plug-in hybrid is read as petrol-electric: B); methane 3,1 c.
* 3 kohta (pakettiauto N1): 0,9 c in the text of 815/2024, whose voimaantulosäännös computes the day's tax by the earlier
  text (943/2018, not read) until 31.12.2025: vans not computed in 2025 (C).
Not modelled (C): perusvero (6-10 §, the CO2 tables of the liite), full hybrids and fuel "other", lorries, kaksikäyttöauto
(an N1 with extra seats, taxed as a car), the M1 motorhome 7 500 kg cap (11 § 4 mom., from 2026). -/
def kvNm : String := "Ajoneuvovero (käyttövoimavero)"
def kvRule (kinds : List String) (fuels : List VehicleFuel) (num : Int) (st : String) : VehicleTax :=
  { name := kvNm, kinds := kinds, fuels := fuels, parts := [(.massKg, { step := 100, steps := [(0, num)], den := 1000000 })],
    proRataDays := true, statute := st }
def kv25 : List VehicleTax :=
  [kvRule ["car"] [.diesel, .lpg, .hydrogen] 200750 "Ajoneuvoverolaki 11 § 1 mom. 1 kohta: 5,5 senttiä a day per started 100 kg of kokonaismassa (x 365)",
   kvRule ["car"] [.electric] 69350 "Ajoneuvoverolaki 11 § 1 mom. 2 kohta a: electric, 1,9 senttiä a day per started 100 kg (x 365)",
   kvRule ["car"] [.pluginHybrid] 34675 "Ajoneuvoverolaki 11 § 1 mom. 2 kohta b: electricity and motor petrol, 0,95 senttiä a day per started 100 kg (x 365; a plug-in hybrid read as petrol-electric, B)",
   kvRule ["car"] [.cng] 113150 "Ajoneuvoverolaki 11 § 1 mom. 2 kohta d: methane, 3,1 senttiä a day per started 100 kg (x 365)"]
def kvF (rules : List VehicleTax) : Family :=
  { name := "5200 Ajoneuvovero (käyttövoimavero)", covers := [.useOfGoods], run := fun _ g _ => vehicleTaxCharges rules g }
/-- the 5200 lines: the 2025 line as it was when the entity has no vehicle -/
def kvNotes (noVeh : List String) (vans : Bool) (rules : List VehicleTax) (g : CanonGlobal) : List String :=
  if g.vehicles.isEmpty then noVeh else
  ["5200 ajoneuvovero: perusvero (ajoneuvoverolaki 6-10 §, CO2 tables of the liite) not computed (grade C); käyttövoimavero (11 §) computed for cars"]
  ++ vehicleTaxUnknown kvNm rules g
  ++ (if vans && g.vehicles.any (fun v => v.kind == .van) then ["5200 käyttövoimavero on vans in 2025 (11 § 1 mom. 3 kohta as in 943/2018, applied until 31.12.2025 by 815/2024): not read, not computed (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.fuel == .hybrid || v.fuel == .other) then ["5200 käyttövoimavero: a full hybrid or fuel 'other' is not matched to an 11 § item (grade C)"] else [])
/-- guards: the sum over the rules that compute vehicle `v` in year `y` -/
def kvSum (ts : List VehicleTax) (y : Nat) (v : Vehicle) : Int :=
  (ts.filter (·.computes y v)).foldl (fun a t => a + t.amount y v) 0

/-! Autovero on a new passenger car (2 Dec 2026). Autoverolaki 1482/1994 6 § (Finlex consolidated text, read 2 Dec
2026): «Uudesta henkilöautosta ja pakettiautosta suoritettava vero on liitteen verotaulukon 1 tai 1 A mukainen
prosenttimäärä auton verotusarvosta»; the percentage follows the CO2 emission of the WLTP measurement (verotaulukko
1 A, column «1.1.2019 ja sen jälkeen sovellettava veroprosentti», 2,7 % at 0 g/km to 48,9 % at 360 g/km or more);
«Jos ... ajoneuvon käyttövoima on yksinomaan sähkö, veron osuus on autoon sovellettavan verotaulukon pienin veron
osuus». Booked for a vehicle of kind car registered in the year (`registeredThisYear`, or `firstRegYear` = the
year) whose `value` is given: the value is read as the verotusarvo (11 §: the general retail value, tax included).
A car without `co2GKm` that is not electric is not charged (the computed emission of verotaulukko 1 needs mass and
power); vans (8 §), used imports and the reductions are not modelled. -/
def autoveroTable1A : List Int :=
  [27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 31, 31,
   31, 31, 32, 32, 32, 32, 32, 33, 33, 33, 34, 34, 34, 34, 35, 35, 35, 36, 36, 36, 36, 37, 37, 37,
   38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 42, 42, 43, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48,
   48, 49, 50, 50, 51, 51, 52, 52, 53, 54, 54, 55, 56, 56, 57, 58, 59, 59, 60, 61, 62, 62, 63, 64,
   65, 66, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 84, 86, 88, 89, 91, 93,
   95, 97, 99, 100, 102, 104, 106, 109, 111, 113, 115, 117, 120, 122, 124, 127, 129, 132, 134, 137, 139, 142, 145, 148,
   150, 153, 156, 159, 162, 165, 168, 171, 174, 177, 180, 183, 186, 190, 193, 196, 200, 203, 206, 210, 213, 217, 220, 224,
   227, 231, 234, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280,
   282, 284, 286, 288, 290, 291, 293, 295, 297, 299, 301, 303, 305, 307, 309, 311, 313, 315, 317, 318, 320, 322, 324, 326,
   328, 330, 331, 333, 335, 337, 339, 341, 342, 344, 346, 348, 349, 351, 353, 355, 356, 358, 360, 362, 363, 365, 367, 368,
   370, 371, 373, 375, 376, 378, 379, 381, 383, 384, 386, 387, 389, 390, 392, 393, 395, 396, 398, 399, 400, 402, 403, 405,
   406, 407, 409, 410, 411, 413, 414, 415, 417, 418, 419, 420, 422, 423, 424, 425, 426, 428, 429, 430, 431, 432, 433, 434,
   436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 454, 455, 456, 457, 458,
   459, 460, 460, 461, 462, 463, 464, 464, 465, 466, 467, 467, 468, 469, 470, 470, 471, 472, 472, 473, 474, 474, 475, 476,
   476, 477, 478, 478, 479, 479, 480, 481, 481, 482, 482, 483, 483, 484, 484, 485, 485, 486, 486, 487, 487, 488, 488, 489,
   489]

def autoveroPermille (v : Vehicle) : Option Int :=
  if v.fuel == .electric then some (autoveroTable1A.getD 0 27)
  else if v.co2GKm < 0 then none
  else some (autoveroTable1A.getD (min v.co2GKm 360).toNat 489)

def autoveroCharges (g : CanonGlobal) : List Charge :=
  g.vehicles.zipIdx.filterMap fun (v, i) =>
    if v.kind != .car || !v.newReg || v.value ≤ 0 then none else
    match autoveroPermille v with
    | none => none
    | some p =>
      some (flatCharge .useOfGoods "Autovero (uusi henkilöauto)" (divR .halfUp (v.value * p) 1000)
        (event := s!"vehicle {i + 1}") (base := v.value)
        (statute := "Autoverolaki 1482/1994 6 §, liitteen verotaulukko 1 A (CO2, WLTP); verotusarvo 11 §"))

def autoveroF : Family :=
  { name := "5200 Autovero (uusi henkilöauto)", covers := [.useOfGoods], run := fun _ g _ => autoveroCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard autoveroTable1A.length == 361
#guard autoveroPermille { kind := "car", fuel := .petrol, co2GKm := 400 } == some 489
#guard autoveroPermille { kind := "car", fuel := .electric } == some 27

-- provenance: statute (expected table parsed from law/autoverolaki_cons_2020_777_fin@_20261212.xml: Autoverolaki, Finlex open-data consolidation statute-consolidated/2020/777 (consolidated 26.6.2026), liite VEROTAULUKKO 1 A, the table 10 § 1 mom. refers to; parser the build tools)
/-- The table is verotaulukko 1 A as in force: the 361 rates for 0 to "360 tai enemmän" g/km. The electric rule (10 § 3 mom.,
"verotaulukon pienin veron osuus") reads index 0, which is the table's minimum. -/
theorem autoveroTable1A_matches_source :
    autoveroTable1A = FiTableAnchorsAutovero.expectedAutoveroTable1A ∧
    autoveroTable1A.all (fun r => decide (autoveroTable1A.getD 0 0 ≤ r)) = true := by decide +kernel

def families : List Family := [kvF kv25, autoveroF]

def absent : List Absent :=
  []

def notes : List String := ["FI gap pass: Kirkollisvero (evankelis-luterilainen ja ortodoksinen kirkko)", "FI 6000 gap pass 2: cited absence withdrawn (OECD Revenue Statistics book revenue under 6000)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  kvNotes [] true kv25 g
  ++ (if true then ["6000 Other taxes (6000): not modelled (grade C: gap pass 2, OECD Revenue Statistics book revenue under 6000)"] else [])


-- 2025 fix guards (builder 5): diesel car 1 500 kg: 15 x 5,5 c x 365 = 301,125 -> 301; 1 501 kg: 16 started 100 kg -> 321;
-- electric 2 000 kg: 20 x 1,9 c x 365 = 138,7 -> 138; plug-in hybrid 1 800 kg: 18 x 0,95 c x 365 = 62,4 -> 62;
-- methane 1 600 kg: 16 x 3,1 c x 365 = 181,04 -> 181; petrol car: no käyttövoimavero; van: not computed in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard kvSum kv25 2025 { kind := "car", fuel := .diesel, massKg := 1500 } == 301
#guard kvSum kv25 2025 { kind := "car", fuel := .diesel, massKg := 1501 } == 321
#guard kvSum kv25 2025 { kind := "car", fuel := .electric, massKg := 2000 } == 138
#guard kvSum kv25 2025 { kind := "car", fuel := .pluginHybrid, massKg := 1800 } == 62
#guard kvSum kv25 2025 { kind := "car", fuel := .cng, massKg := 1600 } == 181
#guard kvSum kv25 2025 { kind := "car", fuel := .petrol, massKg := 1500 } == 0
#guard kvSum kv25 2025 { kind := "van", fuel := .diesel, massKg := 2500 } == 0

end FiGlobal.Other
