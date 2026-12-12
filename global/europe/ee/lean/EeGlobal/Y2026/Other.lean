import EeGlobal.Other
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# EE 2026: mootorsõidukimaks (builder 5, research c2025/ee.json entry 6; MSMS § 12 (10) wired by ownee)
RT consolidated text in force 1.1-31.12.2026 (`rt_msms_114112025027.html`, sha256
`ca3710fc52b4fea20e1537a6edf0b145050d0a95fec80e83cfc43f97d5f59b30`): §§ 11, 13, 14, 15 identical to the 2025 text;
§ 12 gains (10) (RT I, 14.11.2025, 19): "M1-kategooria mootorsõiduk, millel on rohkem kui seitse istekohta,
maksustatakse N1-kategooria mootorsõiduki maksumääraga": a car with more than seven seats is taxed by the N1 rules.
-/

namespace EeGlobal.Y2026.Other
open TaxKernel TaxKernel.Global EeGlobal EeGlobal.Other

/-- § 12 (10) from 1.1.2026: an M1 with more than seven seats is read as N1 -/
def seats8 (v : Vehicle) : Vehicle := if v.kind == "car" && 7 < v.seats then { v with kind := "van" } else v

def rewriteVehJ (kindKey : String) (j : Lean.Json) : Lean.Json :=
  let k := TaxKernel.K.«vehicleKind».str j (strField j kindKey "car")
  if k == "car" && 7 < TaxKernel.K.«seats».int j (-1) then
    match j with
    | .obj _ => (j.setObjVal! TaxKernel.K.«vehicleKind».name (Lean.Json.str "van")).setObjVal! kindKey (Lean.Json.str "van")
    | _ => j
  else j

/-- Rewrites 8+-seat M1 vehicles in `g.raw` (`assets` of kind `vehicle` and `company.vehicles`) to N1 (`van`) for 2026. -/
def prep26 (g : CanonGlobal) : CanonGlobal :=
  if !(g.vehicles.any (fun v => v.kind == "car" && 7 < v.seats)) then g else
  let r1 := match g.raw.getObjVal? TaxKernel.K.«assets».name with
    | .ok (.arr a) => g.raw.setObjVal! TaxKernel.K.«assets».name (Lean.Json.arr (a.map fun x =>
        if TaxKernel.K.«kind».str x == "vehicle" then rewriteVehJ "vehicleKind" x else x))
    | _ => g.raw
  let r2 := match r1.getObjVal? TaxKernel.K.«company».name with
    | .ok co => match co.getObjVal? TaxKernel.K.«vehicles».name with
      | .ok (.arr vs) => r1.setObjVal! TaxKernel.K.«company».name (co.setObjVal! TaxKernel.K.«vehicles».name (Lean.Json.arr (vs.map (rewriteVehJ "kind"))))
      | _ => r1
    | _ => r1
  match parseGlobal r2 with
  | .ok g2 => g2
  | .error _ => g

/-- Mootorsõidukimaksu seadus § 14 (1) (RT I, 14.11.2025, 27, in force 2026): the factor is « 0,92, kui
mootorsõiduki esmase registreerimise kuupäevast on maksustamisperioodi alguse kuupäevaks möödunud vähemalt 5
aastat », 0,84 at « vähemalt 6 aastat », and so on. The period starts on 1 January, so a vehicle first registered
during calendar year R has completed (year - R - 1) years by then: 5 years have passed from calendar difference 6.
The input states the year of first registration only; every date in it but 1 January gives this count. -/
def mvtAge26 : List (Int × Int) := mvtAge.map (fun (a, f) => (a + 1, f))
/-- § 11 (1)-(2) count age the same way: « möödunud kuni kümme aastat » and « üle kümne aasta, kuid mitte rohkem kui
20 aastat » are full years by 1 January 2026, so the L-category age windows `(lo, hi]` (calendar difference) move up by
one as well: up to 10 full years = difference up to 11, 11 to 20 full years = difference 12 to 21 (reviewer B1, 11 Dec 2026;
before, a motorcycle with 10 full years got the over-ten rate and one with 20 full years no rate). -/
def shiftAge26 (t : VehicleTax) : VehicleTax :=
  { t with «when» := t.«when».map (fun (a, lo, hi) => match a with
      | .age => (a, (if lo < 0 then lo else lo + 1), (if hi < 0 then hi else hi + 1))
      | _ => (a, lo, hi)) }
def mvt26 : List VehicleTax := mvt25.map (fun t => if t.ageFactors.isEmpty then shiftAge26 t else { t with ageFactors := mvtAge26 })
def families : List Family := [mvtF mvt26 prep26]
def notes26 (_g : CanonGlobal) : List String := []

-- 2026: an 8-seat petrol car of 260 g/km, 3 years: N1 rules 50 + 46 x 3 + 10 x 3,5 = 223 (2025, M1: 50 + 99 + 175 + 240 = 564)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mvtSum mvt25 2026 (seats8 { kind := "car", fuel := .petrol, co2GKm := 260, seats := 8, firstRegYear := 2023 }) == 223
#guard mvtSum mvt25 2025 { kind := "car", fuel := .petrol, co2GKm := 260, seats := 8, firstRegYear := 2023 } == 564
#guard mvtSum mvt25 2026 (seats8 { kind := "car", fuel := .petrol, co2GKm := 160, massKg := 1500, seats := 5, firstRegYear := 2024 }) == 184
-- § 14 (1) 1): first registered in 2020, on 1.1.2026 five full years have passed, not six: 50 + 0,92 x 99 = 141
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mvtSum mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 150, massKg := 1590, firstRegYear := 2020 } == 141
#guard mvtSum mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 150, massKg := 1590, firstRegYear := 2021 } == 149

end EeGlobal.Y2026.Other


-- B1 statute tests: begin (Mootorsõidukimaksu seadus, consolidated text in force 1.1-31.12.2026, law/rt_msms_114112025027.html;
-- expected values are hand calculations from the quoted words, not the model output. firstRegYear R is read as a first
-- registration on a day other than 1 January of R (the input gives the year only), so by 1.1.2026, 2025 - R full years have passed)
-- provenance: statute (MSMS § 14 (1): « 0,92, kui ... möödunud vähemalt 5 aastat » ... « 0,1 ... vähemalt 15 aastat », « 0 ... vähemalt 20 aastat »; (2) « Mootorsõidukimaksu määra kordajat rakendatakse mootorsõidukimaksu summale, millest on lahutatud baasosa »; § 12 (1) 1) « baasosa 50 eurot », 3) mass part 0,40 euro a kg above 2000 kg « kuni summani 400 eurot »: petrol car, 117 g/km, 3 000 kg = 50 + factor x 400, quoted)
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 3000, firstRegYear := 2021 } == 450  -- 4 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 3000, firstRegYear := 2020 } == 418  -- 5 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 3000, firstRegYear := 2019 } == 386  -- 6 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 3000, firstRegYear := 2018 } == 350  -- 7 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 3000, firstRegYear := 2017 } == 318  -- 8 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 3000, firstRegYear := 2016 } == 286  -- 9 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 3000, firstRegYear := 2015 } == 254  -- 10 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 3000, firstRegYear := 2014 } == 222  -- 11 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 3000, firstRegYear := 2013 } == 190  -- 12 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 3000, firstRegYear := 2012 } == 154  -- 13 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 3000, firstRegYear := 2011 } == 122  -- 14 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 3000, firstRegYear := 2010 } == 90  -- 15 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 3000, firstRegYear := 2006 } == 90  -- 19 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 3000, firstRegYear := 2005 } == 50  -- 20 full years
-- provenance: statute (MSMS § 12 (1) 3) « kuni summani 400 eurot » caps the mass part, and § 14 (2) multiplies the rate less the base part: 3 500 kg, 5 full years = 50 + 0,92 x 400 = 418, quoted)
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 3500, firstRegYear := 2020 } == 418
-- provenance: statute (MSMS § 12 (1) 2) « iga CO 2 gramm vahemikus 118–150 ... 3 euroga, ... 151–200 ... 3,5 euroga ning ... 201 ja enam ... 4 euroga » and § 14 (1): 25 131 g/km gives 99 + 175 + 4 x 24 931 = 99 998 euro before the factor; the tax is within one euro of 50 + 99 998 x factor, so each factor is checked to its second decimal, quoted)
#guard (100 * EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 25131, massKg := 1500, firstRegYear := 2020 } - 9204816).natAbs < 100  -- 5 full years, factor 0,92
#guard (100 * EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 25131, massKg := 1500, firstRegYear := 2019 } - 8404832).natAbs < 100  -- 6 full years, factor 0,84
#guard (100 * EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 25131, massKg := 1500, firstRegYear := 2018 } - 7504850).natAbs < 100  -- 7 full years, factor 0,75
#guard (100 * EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 25131, massKg := 1500, firstRegYear := 2017 } - 6704866).natAbs < 100  -- 8 full years, factor 0,67
#guard (100 * EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 25131, massKg := 1500, firstRegYear := 2016 } - 5904882).natAbs < 100  -- 9 full years, factor 0,59
#guard (100 * EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 25131, massKg := 1500, firstRegYear := 2015 } - 5104898).natAbs < 100  -- 10 full years, factor 0,51
#guard (100 * EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 25131, massKg := 1500, firstRegYear := 2014 } - 4304914).natAbs < 100  -- 11 full years, factor 0,43
#guard (100 * EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 25131, massKg := 1500, firstRegYear := 2013 } - 3504930).natAbs < 100  -- 12 full years, factor 0,35
#guard (100 * EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 25131, massKg := 1500, firstRegYear := 2012 } - 2604948).natAbs < 100  -- 13 full years, factor 0,26
#guard (100 * EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 25131, massKg := 1500, firstRegYear := 2011 } - 1804964).natAbs < 100  -- 14 full years, factor 0,18
#guard (100 * EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 25131, massKg := 1500, firstRegYear := 2010 } - 1004980).natAbs < 100  -- 15 full years, factor 0,10
-- provenance: statute (MSMS § 12 (1) 1)-2): petrol car new in 2025, 160 g/km = 50 + 33 x 3 + 10 x 3,5 = 184; 201 g/km = 50 + 99 + 175 + 4 = 328, quoted)
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 160, massKg := 1500, firstRegYear := 2025 } == 184
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 201, massKg := 1500, firstRegYear := 2025 } == 328
-- provenance: statute (MSMS § 12 (1) 3): « välise laadimisvõimalusega mootorsõiduki ... „OVC-HEV” ... 2200-kilogrammist täismassi ületav iga kilogramm korrutatakse 0,40 euroga kuni summani 400 eurot »: 2 700 kg = 50 + 200 = 250, 3 500 kg = 50 + 400 = 450; petrol 2 500 kg = 50 + 200 = 250, quoted)
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .pluginHybrid, co2GKm := 117, massKg := 2700, firstRegYear := 2025 } == 250
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .pluginHybrid, co2GKm := 117, massKg := 3500, firstRegYear := 2025 } == 450
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .petrol, co2GKm := 117, massKg := 2500, firstRegYear := 2025 } == 250
-- provenance: statute (MSMS § 12 (8) 2): täiselektriline: « 2400-kilogrammist täismassi ületav iga kilogramm korrutatakse 0,40 euroga kuni summani 440 eurot »: 3 000 kg = 50 + 240 = 290; 3 600 kg = 50 + 440 = 490, quoted)
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .electric, massKg := 3000, firstRegYear := 2025 } == 290
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "car", fuel := .electric, massKg := 3600, firstRegYear := 2025 } == 490
-- provenance: statute (MSMS § 13 (1): N1 base 50 euro, « iga CO 2 gramm vahemikus 205–250 ... 3 euroga, ... 251–300 ... 3,5 euroga ning ... 301 ja enam ... 4 euroga »: diesel van 260 g/km = 50 + 138 + 35 = 223, 301 g/km = 50 + 138 + 175 + 4 = 367; (9) täiselektriline: « baasosast, mis on 30 eurot », quoted)
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "van", fuel := .diesel, co2GKm := 260, firstRegYear := 2025 } == 223
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "van", fuel := .diesel, co2GKm := 301, firstRegYear := 2025 } == 367
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "van", fuel := .electric, firstRegYear := 2025 } == 30
-- provenance: statute (MSMS § 11 (1): « möödunud kuni kümme aastat »: « 30 eurot ... 51–125 », « 45 eurot ... 126–500 », « 60 eurot ... 501–1000 », « 75 eurot ... 1001–1500 », « 90 eurot ... ületab 1500 kuupsentimeetrit »; 5 full years, quoted)
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 50, firstRegYear := 2020 } == 0
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 51, firstRegYear := 2020 } == 30
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 125, firstRegYear := 2020 } == 30
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 126, firstRegYear := 2020 } == 45
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 500, firstRegYear := 2020 } == 45
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 501, firstRegYear := 2020 } == 60
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1000, firstRegYear := 2020 } == 60
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1001, firstRegYear := 2020 } == 75
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1500, firstRegYear := 2020 } == 75
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1501, firstRegYear := 2020 } == 90
-- provenance: statute (MSMS § 11 (2): « üle kümne aasta, kuid mitte rohkem kui 20 aastat »: « 30 eurot ... 126–500 », « 45 eurot ... 501–1000 », « 60 eurot ... 1001–1500 », « 75 eurot ... ületab 1500 »; 13 full years, quoted)
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 125, firstRegYear := 2012 } == 0
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 126, firstRegYear := 2012 } == 30
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 500, firstRegYear := 2012 } == 30
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 501, firstRegYear := 2012 } == 45
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1000, firstRegYear := 2012 } == 45
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1001, firstRegYear := 2012 } == 60
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1500, firstRegYear := 2012 } == 60
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1501, firstRegYear := 2012 } == 75
-- provenance: statute (MSMS § 11 (1)-(2) at the age limits, each cm3 band: 0 and 10 full years « kuni kümme aastat » = table (1); 11 and 20 full years « üle kümne aasta, kuid mitte rohkem kui 20 aastat » = table (2) (« 30 eurot ... 126–500 » ... « 75 eurot ... ületab 1500 »); 21 full years: no § 11 rate, quoted)
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 51, firstRegYear := 2025 } == 30  -- 0 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 126, firstRegYear := 2025 } == 45  -- 0 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 501, firstRegYear := 2025 } == 60  -- 0 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 600, firstRegYear := 2025 } == 60  -- 0 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1001, firstRegYear := 2025 } == 75  -- 0 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1501, firstRegYear := 2025 } == 90  -- 0 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 51, firstRegYear := 2015 } == 30  -- 10 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 126, firstRegYear := 2015 } == 45  -- 10 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 501, firstRegYear := 2015 } == 60  -- 10 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 600, firstRegYear := 2015 } == 60  -- 10 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1001, firstRegYear := 2015 } == 75  -- 10 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1501, firstRegYear := 2015 } == 90  -- 10 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 125, firstRegYear := 2014 } == 0  -- 11 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 126, firstRegYear := 2014 } == 30  -- 11 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 501, firstRegYear := 2014 } == 45  -- 11 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 600, firstRegYear := 2014 } == 45  -- 11 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1001, firstRegYear := 2014 } == 60  -- 11 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1501, firstRegYear := 2014 } == 75  -- 11 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 125, firstRegYear := 2005 } == 0  -- 20 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 126, firstRegYear := 2005 } == 30  -- 20 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 501, firstRegYear := 2005 } == 45  -- 20 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 600, firstRegYear := 2005 } == 45  -- 20 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1001, firstRegYear := 2005 } == 60  -- 20 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1501, firstRegYear := 2005 } == 75  -- 20 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 125, firstRegYear := 2004 } == 0  -- 21 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 126, firstRegYear := 2004 } == 0  -- 21 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 501, firstRegYear := 2004 } == 0  -- 21 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 600, firstRegYear := 2004 } == 0  -- 21 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1001, firstRegYear := 2004 } == 0  -- 21 full years
#guard EeGlobal.Other.mvtSum EeGlobal.Y2026.Other.mvt26 2026 { kind := "motorcycle", engineCcm := 1501, firstRegYear := 2004 } == 0  -- 21 full years
-- B1 statute tests: end
