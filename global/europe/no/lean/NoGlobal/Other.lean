import NoGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# NO 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes (none recorded by the registry): tried registry row: no other notable tax; no provision read; would unlock: a statement in the statute or the tax authority's list of taxes for 2025

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: minor: no other national tax recorded by the registry; to confirm against the country's list of taxes


## 5200 Trafikkforsikringsavgift (pass 11, kernel 2.4.0, grade A)
Source: Stortingsvedtak om avgift på trafikkforsikringer for 2025, Lovdata LTI/forskrift/2024-12-13-3212 (`no/law/stv_tfa2025.txt`).
* § 1: the tax is due on the compulsory motor liability insurance of Norwegian-registered vehicles; § 2: kroner per day by group and by the date of the contract's main renewal (before 1 March 2024 / 1 March 2024 to February 2025 / from 1 March 2025)
* group a (cars, vans and other vehicles listed): 8,38 / 7,60 / 6,38; group b (diesel without a factory particle filter): 9,84 / 9,11 / 7,93; group d (motorcycles): 6,10 / 5,23 / 5,39; group e (incl. vehicles of 30 years or more): 1,42 / 0,37 / 0,38; group f (electricity only, incl. fuel cells): 8,38 / 8,70 / 8,96
* the model takes a contract renewed on 1 January 2025 (the middle column for the whole year, x 365 days)


## 5200 Engangsavgift på motorvogner (pass 11, kernel 2.4.0, grade A)
Source: Stortingsvedtak om engangsavgift på motorvogner mv. for 2025, Lovdata LTI/forskrift/2024-12-13-3211 (`no/law/stv_engangs2025.txt`).
* § 2: for passenger cars (group a) 12,44 kr per kg of the egenvekt above 500 kg, in addition to § 3
* § 3(a): verified ordinary factory-new petrol/diesel cars include the additional weight bands, approved NOx and WLTP CO2. The first taxable gram moves from 71 to 61 on 1 April. The January–March low-emissions deduction is computed only where § 3(a) remains nonnegative.
* § 3(b): verified ordinary factory-new petrol/diesel class-2 vans instead use 20% of the § 3(a) weight and 75% of the § 3(a) NOₓ components, with separate CO₂ bands and the 1 April change. § 2 does not apply.
* § 3(f): verified ordinary factory-new petrol motorcycles use the approved CO₂/displacement or fixed/power/displacement schedule, according to the documented basis. § 5 adds the group-f recycling levy.
* § 5: vrakpantavgift 2 400 kr per car of group a (booked with the registration)

* **6000 not levied (cited, gap pass, grade B)**: OECD Revenue Statistics detailed table (sdmx.oecd.org, OECD.CTP.TPS DSD_REV_OECD@DF_REVNOR v2.0, fetched 2026-11-22 with a plain research user-agent, copy `tools/in_gap2/oecd/NOR.csv`, SHA256SUMS; general government S13; 2025 not yet published): heading 6000 total 0 in 2021-2024: the OECD books no revenue under heading 6000 in any of 2021-2024 (guide § 85: taxes on bases other than those of 1000-5000) (OECD Revenue Statistics 2021-2024 (2025 not yet published); no 6000 tax known in the national law read)
-/

namespace NoGlobal.Other
open TaxKernel TaxKernel.Global

/-- guards: the amount of the first tax of `ts` that computes vehicle `v` in 2025 (-1: none computes it) -/
def p11amt (ts : List VehicleTax) (v : Vehicle) : Int :=
  match ts.find? (·.computes 2025 v) with
  | some t => t.amount 2025 v
  | none => -1

/-- daily rates in øre x 365 (multiplierBp 100: kroner) -/
def p11noT (ks : List String) (fs : List VehicleFuel) (w : List (VehicleAttr × Int × Int)) (perDay : Int) (st : String) : VehicleTax :=
  { name := "Trafikkforsikringsavgift", kinds := ks, fuels := fs, «when» := w, fixed := perDay * 365, multiplierBp := 100, statute := st }
def p11noTfa : List VehicleTax :=
  [p11noT ["car", "van", "motorcycle"] [] [(.age, 29, VehicleTax.noBound)] 37 "Stortingsvedtak om avgift på trafikkforsikringer 2025 § 2, avgiftsgruppe e nr. 10 (30 years or older): 0,37 kr per day",  p11noT ["car", "van"] [.electric, .hydrogen] [] 870 "Stortingsvedtak om avgift på trafikkforsikringer 2025 § 2, avgiftsgruppe f (electricity only, incl. fuel cells): 8,70 kr per day (contract with hovedforfall from 1 March 2024 to February 2025)",  p11noT ["car", "van"] [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other] [] 760 "Stortingsvedtak om avgift på trafikkforsikringer 2025 § 2, avgiftsgruppe a: 7,60 kr per day (contract with hovedforfall from 1 March 2024 to February 2025)",  p11noT ["motorcycle"] [] [] 523 "Stortingsvedtak om avgift på trafikkforsikringer 2025 § 2, avgiftsgruppe d: 5,23 kr per day (contract with hovedforfall from 1 March 2024 to February 2025)"]

private def vehicleRecords (g : CanonGlobal) : List (Vehicle × Lean.Json) :=
  let assetRecords := g.assets.zipIdx.filterMap fun (asset, index) =>
    if asset.kind == .vehicle then some (assetJson g index) else none
  let companyRecords := if g.entity == .company then
    (TaxKernel.K.«vehicles».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList else []
  g.vehicles.zip (assetRecords ++ companyRecords)

private def trafficDayOfYear (year month day : Nat) : Nat :=
  (List.range (month - 1)).foldl (fun total offset => total + daysInMonth year (offset + 1)) day

private def datedTrafficInsurance (year : Nat) (vehicle : Vehicle) (raw : Lean.Json) :
    Option (Nat × Int × String) := do
  if vehicle.firstRegYear == 0 || vehicle.firstRegYear > year || year - vehicle.firstRegYear >= 30 ||
      (year != 2025 && year != 2026) then none else
  let electricVan := vehicle.kind == "van" && ([.electric, .hydrogen] : List VehicleFuel).contains vehicle.fuel
  let policyKey ← if electricVan then some "noElectricVanTrafficInsurance"
    else if (vehicle.kind == "car" || vehicle.kind == "van") && vehicle.fuel == .diesel then
      some "noDieselTrafficInsurance" else none
  let policy := raw.getObjValD policyKey
  if !TaxKernel.K.«verifiedOrdinaryDomesticPolicy».bool policy then none else
  let (startYear, startMonth, startDay) ← isoYmd? (TaxKernel.K.«effectiveDate».str policy)
  let (endYear, endMonth, endDay) ← isoYmd? (TaxKernel.K.«lastCoveredDate».str policy)
  let firstDay := trafficDayOfYear startYear startMonth startDay
  let lastDay := trafficDayOfYear endYear endMonth endDay
  if startYear != year || endYear != year || lastDay < firstDay then none else
  let (group, rate, perDay) ← if electricVan then do
    let weight := TaxKernel.K.«registeredUnladenKg».int policy
    if weight <= 0 then none else
    let light := year == 2026 && weight < 1785
    let group := if light then "g («varebiler med egenvekt under 1 785 kg»)" else "f"
    let (rate, perDay) : Int × String :=
      if year == 2025 then (if startMonth < 3 then (870, "8,70") else (896, "8,96"))
      else if startMonth < 3 then (896, "8,96") else if light then (0, "0") else (916, "9,16")
    some (group, rate, perDay)
  else do
    let fitted ← (policy.getObjValAs? Bool "hasFactoryFittedParticulateFilter").toOption
    let (rate, perDay) : Int × String :=
      if fitted then
        if year == 2025 && startMonth < 3 then (760, "7,60")
        else if year == 2026 && startMonth >= 3 then (652, "6,52") else (638, "6,38")
      else
        if year == 2025 && startMonth < 3 then (911, "9,11")
        else if year == 2026 && startMonth >= 3 then (810, "8,10") else (793, "7,93")
    some ((if fitted then "a" else "b"), rate, perDay)
  let decision := if year == 2025 then "FOR-2024-12-13-3212" else "FOR-2025-12-18-2756"
  let statute := s!"{decision} § 2, avgiftsgruppe {group}: {perDay} kr per døgn; FOR-2001-12-11-1451 §§ 3-23-2 and 3-23-4."
  some (lastDay - firstDay + 1, rate, statute)

def trafficInsuranceCharges (legacy : List VehicleTax) (g : CanonGlobal) : List Charge :=
  (vehicleRecords g).zipIdx.filterMap fun ((vehicle, raw), index) =>
    match datedTrafficInsurance g.year vehicle raw with
    | some (days, rate, statute) => some (charge .useOfGoods "Trafikkforsikringsavgift" (Int.ofNat days)
        id (fun base => base * rate / 100) (event := s!"vehicle {index + 1} ({vehicle.source})") (statute := statute))
    | none => (legacy.find? (·.computesIn g vehicle)).map (·.toChargeIn g vehicle index)

def hasUndatedTrafficInsurance (g : CanonGlobal) : Bool :=
  (vehicleRecords g).any fun (vehicle, raw) => (datedTrafficInsurance g.year vehicle raw).isNone

def hasUnverifiedDieselTrafficInsurance (g : CanonGlobal) : Bool :=
  (vehicleRecords g).any fun (vehicle, raw) =>
    vehicle.fuel == .diesel && (datedTrafficInsurance g.year vehicle raw).isNone

/-- engangsavgift § 2: 12,44 kr per kg of egenvekt above 500 kg (den 100: kroner); § 5: vrakpantavgift 2 400 kr -/
def p11noEng : List VehicleTax :=
  [{ name := "Engangsavgift på motorvogner", kinds := ["car"], fuels := [.electric, .hydrogen], occasion := .registration, fixed := 2400,    parts := [(.massKg, { steps := [(500, 1244)], den := 100 })],    statute := "Stortingsvedtak om engangsavgift på motorvogner mv. 2025 § 2 (12,44 kr per kg of egenvekt above 500 kg; § 3 applies only to piston combustion engines), § 5 (vrakpantavgift 2 400 kr)" }]

private def registrationWeight25 (mass : Int) : Int :=
  QtyTable.marginalNum [(500, 2985), (1200, 7438), (1400, 23245), (1500, 27034)] mass

private def class2VanRegistration (year month : Nat) (mass co2 : Int) (facts : Lean.Json) :
    Option (Int × Int × String) := do
  if year == 2025 then
    let nox ← (facts.getObjValAs? Int "approvedNoxMgKm").toOption
    if nox < 0 then none else
    let rates := if month < 4 then [(84, 44497), (114, 49865), (150, 96789)]
      else [(84, 48947), (114, 54852), (150, 106458)]
    let emissions := QtyTable.marginalNum rates co2
    let deduction := if month < 4 then QtyTable.marginalNum [(0, 27413), (36, 32251)] (84 - co2) else 0
    let combustionHundredthsOfOre := registrationWeight25 mass * 20 + nox * 8588 * 75 + (emissions - deduction) * 100
    if combustionHundredthsOfOre < 0 then none else
    some (mass, (24000000 + combustionHundredthsOfOre) / 10000,
      "FOR-2024-12-13-3211 §§ 1, 3(b), 5 and 7 (CO₂ schedule changes 1 April 2025); FOR-2001-03-19-268 § 2-3.")
  else
    let firstRate := if month < 9 then 300 else 450
    let emissions := QtyTable.marginalNum [(0, firstRate), (100, 600), (150, 1200)] co2
    some (mass, 2400 + 30 * pos (mass - 1200) + emissions,
      "FOR-2025-12-18-2755 §§ 1, 3(b), 5 and 7; FOR-2026-06-19-1246 (CO₂ schedule changes 1 September 2026); FOR-2001-03-19-268 §§ 2-3 and 3-1.")

private def firstRegistrationMonth (year : Nat) (vehicle : Vehicle) (facts : Lean.Json) : Option Nat := do
  if (year != 2025 && year != 2026) || !vehicle.newReg || vehicle.firstRegYear != year then none else
  let (regYear, month, day) ← isoYmd? (TaxKernel.K.«registrationDate».str facts)
  if regYear != year || (vehicle.firstRegMonth != 0 && vehicle.firstRegMonth != month) ||
      (vehicle.firstRegDay != 0 && vehicle.firstRegDay != day) then none else
  some month

private def motorcycleRegistration (year : Nat) (vehicle : Vehicle) (raw : Lean.Json) : Option (Int × Int × String) := do
  let facts := raw.getObjValD TaxKernel.K.«noNewPetrolMotorcycleRegistration».name
  if vehicle.fuel != .petrol || !TaxKernel.K.«verifiedOrdinaryNewMotorcycle».bool facts then none else
  let _ ← firstRegistrationMonth year vehicle facts
  let displacement ← (facts.getObjValAs? Int "approvedDisplacementCcm").toOption
  if displacement <= 0 then none else
  let older := year == 2025
  let components ← match TaxKernel.K.«assessmentBasis».str facts with
    | "documentedRequired" => do
      let co2 ← (facts.getObjValAs? Int "approvedCo2GKm").toOption
      if co2 <= 0 then none else
      let emissions := QtyTable.marginalNum (if older then [(75, 79095), (135, 106948)] else [(75, 80835), (135, 109301)]) co2
      let displacementTax := QtyTable.marginalNum (if older then [(500, 3555), (900, 8307)] else [(500, 3633), (900, 8490)]) displacement
      some (emissions + displacementTax)
    | "noDutyNoAcceptedData" => do
      if (facts.getObjVal? TaxKernel.K.«approvedCo2GKm».name).toOption.isSome then none else
      let power ← (facts.getObjValAs? Int "approvedPowerKw").toOption
      if power <= 0 then none else
      let (fixed, powerRate) : Int × Int := if older then (959547, 30385) else (980657, 31053)
      let displacementTax := QtyTable.marginalNum (if older then [(500, 3905), (900, 8565)] else [(500, 3991), (900, 8754)]) displacement
      some (fixed + pos (power - 11) * powerRate + displacementTax)
    | _ => none
  let decision := if older then "FOR-2024-12-13-3211" else "FOR-2025-12-18-2755"
  some (displacement, (50000 + components) / 100, s!"{decision} §§ 1, 3(f), 5 and 7; FOR-2001-03-19-268 §§ 3-1 and 3-2.")

private def combustionRegistration (year : Nat) (vehicle : Vehicle) (raw : Lean.Json) : Option (Int × Int × String) := do
  let isVan := vehicle.kind == "van"
  if (!isVan && vehicle.kind != "car") || (vehicle.fuel != .petrol && vehicle.fuel != .diesel) then none else
  let facts := raw.getObjValD (if isVan then "noNewCombustionVanRegistration" else "noNewCombustionVehicleRegistration")
  if !boolField facts (if isVan then "verifiedOrdinaryNewClass2Van" else "verifiedOrdinaryNewPassengerCar") then none else
  let month ← firstRegistrationMonth year vehicle facts
  let mass ← (facts.getObjValAs? Int "registeredUnladenKg").toOption
  let co2 ← (facts.getObjValAs? Int "approvedWltpCo2GKm").toOption
  if mass <= 0 || co2 <= 0 then none else
  if isVan then class2VanRegistration year month mass co2 facts else
  if year == 2025 then
    let nox ← (facts.getObjValAs? Int "approvedNoxMgKm").toOption
    if nox < 0 then none else
    let cutoff := if month < 4 then 70 else 60
    let weight := registrationWeight25 mass
    let emissions := QtyTable.marginalNum [(cutoff, 144472), (118, 161896), (155, 314249), (225, 501288)] co2
    let lowCo2Deduction := if month < 4 then QtyTable.marginalNum [(0, 91374), (20, 107503)] (70 - co2) else 0
    let combustion := weight + 8588 * nox + emissions - lowCo2Deduction
    if combustion < 0 then none else
    let øre := 240000 + pos (mass - 500) * 1244 + combustion
    some (mass, øre / 100, "FOR-2024-12-13-3211 §§ 1–3(a), 5 and 7 (CO₂ schedule changes 1 April 2025).")
  else
    let emissions := QtyTable.marginalNum [(0, 80000), (100, 160000), (150, 320000), (225, 500000)] co2
    let øre := 240000 + pos (mass - 500) * 1271 + pos (mass - 1200) * 26000 + emissions
    some (mass, øre / 100, "FOR-2025-12-18-2755 §§ 1–3(a) and 5; FOR-2001-03-19-268 § 3-1.")

/-- Forskrift om engangsavgift på motorvogner (FOR-2001-03-19-268, lovdata.no) § 3-3: "Ved første gangs registrering
av brukte motorvogner gjøres det følgende fradrag i avgiften": per cent by age ("Alder over 1 måned 2 pst." ...
"Alder over 5 år 50 pst." ... "Alder 20 år eller eldre 100 pst"). `months` = complete months of age, `extra` = days
beyond them. -/
private def bruksfradragPct (months : Nat) (extra : Bool) : Int :=
  if months ≥ 240 then 100 else
  let table : List (Nat × Int) := [(1, 2), (2, 4), (3, 6), (4, 8), (5, 10), (6, 12), (7, 14), (8, 15), (9, 16), (10, 17),
    (11, 18), (12, 19), (14, 20), (16, 21), (18, 22), (20, 23), (22, 24), (24, 26), (30, 30), (36, 33), (42, 37), (48, 40),
    (54, 44), (60, 50), (66, 54), (72, 58), (78, 62), (84, 66), (90, 70), (96, 74), (102, 78), (108, 82), (120, 90),
    (132, 91), (144, 92), (156, 93), (168, 94), (180, 95), (192, 96), (216, 98)]
  table.foldl (fun acc (t, p) => if months > t || (months == t && extra) then p else acc) 0

/-- A used petrol or diesel passenger car first registered abroad in an earlier year and registered in Norway in 2026
(Stortingsvedtak om engangsavgift 2026, FOR-2025-12-18-2755, § 2: 12,71 kr per kg above 500 kg; § 3 (a): 260 kr per kg
above 1 200 kg and CO₂ per g/km 800 / 1 600 / 3 200 / 5 000; § 4: bruksfradrag in the avgift of §§ 2 and 3 by age;
§ 5: vrakpantavgift 2 400 kr, not reduced). Read from the record: `massKg` (egenvekt), `co2GKm`, first registration
(`firstRegYear`, month and day when given) and the day of registration here (`heldFrom`, else 1 July). The floor of
§ 3-3 (never below the avgift of a vehicle 20 years old) and the alternative value-based deduction of § 3-4 are not
modelled. -/
private def usedImportRegistration (year : Nat) (vehicle : Vehicle) (raw : Lean.Json) : Option (Int × Int × String) := do
  if year != 2026 || vehicle.kind != "car" || (vehicle.fuel != .petrol && vehicle.fuel != .diesel) then none else
  if !vehicle.newReg || vehicle.firstRegYear == 0 || vehicle.firstRegYear ≥ year || vehicle.massKg ≤ 0 || vehicle.co2GKm < 0 then none else
  let (regMonth, regDay) : Nat × Nat := match isoYmd? (TaxKernel.K.«heldFrom».str raw) with
    | some (y, m, d) => if y == year then (m, d) else (7, 1)
    | none => (7, 1)
  let firstMonth := if vehicle.firstRegMonth == 0 then regMonth else vehicle.firstRegMonth
  let firstDay := if vehicle.firstRegMonth == 0 || vehicle.firstRegDay == 0 then regDay else vehicle.firstRegDay
  let total : Int := ((year - vehicle.firstRegYear) * 12 + regMonth : Nat) - (firstMonth : Int) - (if regDay < firstDay then 1 else 0)
  let months := total.toNat
  let pct := bruksfradragPct months (regDay != firstDay)
  let mass := vehicle.massKg
  let emissions := QtyTable.marginalNum [(0, 80000), (100, 160000), (150, 320000), (225, 500000)] vehicle.co2GKm
  let before := pos (mass - 500) * 1271 + pos (mass - 1200) * 26000 + emissions
  let øre := 240000 + before * (100 - pct) / 100
  some (mass, øre / 100, s!"FOR-2025-12-18-2755 §§ 1, 2, 3 (a), 4 and 5; FOR-2001-03-19-268 § 3-3 (bruksfradrag {pct} % for an age of {months} months).")

private def verifiedRegistration (year : Nat) (vehicle : Vehicle) (raw : Lean.Json) : Option (Int × Int × String) :=
  if vehicle.kind == "motorcycle" then motorcycleRegistration year vehicle raw else
  match combustionRegistration year vehicle raw with
  | some r => some r
  | none => usedImportRegistration year vehicle raw

def registrationCharges (legacy : List VehicleTax) (g : CanonGlobal) : List Charge :=
  (vehicleRecords g).zipIdx.filterMap fun ((vehicle, raw), index) =>
    match verifiedRegistration g.year vehicle raw with
    | some (base, amount, statute) => some (charge .useOfGoods "Engangsavgift på motorvogner" base
        id (fun _ => amount) (event := s!"vehicle {index + 1} ({vehicle.source})") (statute := statute))
    | none => (legacy.find? (·.computesIn g vehicle)).map (·.toChargeIn g vehicle index)

def hasLegacyRegistration (g : CanonGlobal) : Bool :=
  (vehicleRecords g).any fun (vehicle, raw) => vehicle.newReg && (verifiedRegistration g.year vehicle raw).isNone

def hasUncomputedRegistration (legacy : List VehicleTax) (g : CanonGlobal) : Bool :=
  (vehicleRecords g).any fun (vehicle, raw) =>
    vehicle.newReg && !(legacy.any (·.selects g.year vehicle)) && (verifiedRegistration g.year vehicle raw).isNone

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5200 Trafikkforsikringsavgift (pass 11)", covers := [.useOfGoods],
     run := fun args g prev =>
       trafficInsuranceCharges p11noTfa g },
   { name := "5200 Engangsavgift på motorvogner (pass 11)", covers := [.useOfGoods],
     run := fun args g prev =>
       registrationCharges p11noEng g }]

def absent : List Absent :=
  [{ oecd := .other, why := "the OECD books no revenue under heading 6000 in any of 2021-2024 (guide § 85: taxes on bases other than those of 1000-5000)" }]

def notes : List String := ["NO 5200 Trafikkforsikringsavgift pass 11: Lovdata (`no/law/stv_tfa2025.txt`) (grade A)", "NO 5200 Engangsavgift på motorvogner pass 11: Lovdata (`no/law/stv_engangs2025.txt`) (grade A)", "NO 6000 gap pass: not levied (cited, B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown "Trafikkforsikringsavgift" p11noTfa g).isEmpty then ["5200 Trafikkforsikringsavgift: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if !(vehicleTaxUnmatched "Trafikkforsikringsavgift" p11noTfa g).isEmpty then ["5200 Trafikkforsikringsavgift: a vehicle no rule reaches: tractors, mopeds, motor equipment and other groups (grade C)"] else [])
  ++ (if hasUndatedTrafficInsurance g then ["5200 trafikkforsikringsavgift: the insurance contract is taken as renewed on 1 January 2025 (column 'fra 1. mars 2024 t.o.m. februar 2025' all year); a renewal from March 2025 gives the lower last column (grade C for the split)"] else [])
  ++ (if hasUnverifiedDieselTrafficInsurance g then ["5200 trafikkforsikringsavgift: a diesel vehicle is taken as having a factory-fitted particle filter (group a, not b)"] else [])
  ++ (if !(vehicleTaxUnknown "Engangsavgift på motorvogner" p11noEng g).isEmpty then ["5200 Engangsavgift på motorvogner: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if hasUncomputedRegistration p11noEng g then ["5200 Engangsavgift på motorvogner: ordinary new combustion cars need verified registration and approved weight, CO₂ and NOₓ; other groups or special cases may not be covered (grade C)"] else [])
  ++ (if hasLegacyRegistration g then ["5200 engangsavgift: massKg is read as the egenvekt; the bruksfradrag for a used import (§ 4) is not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p11amt p11noTfa { kind := "car", fuel := .petrol, firstRegYear := 2020 } == 2774
#guard p11amt p11noTfa { kind := "car", fuel := .electric, firstRegYear := 2023 } == 3175
#guard p11amt p11noTfa { kind := "car", fuel := .petrol, firstRegYear := 1990 } == 135
#guard p11amt p11noTfa { kind := "motorcycle", fuel := .petrol, firstRegYear := 2015 } == 1908
#guard p11amt p11noEng { kind := "car", fuel := .electric, massKg := 2100, firstRegYear := 2025, newReg := true } == 22304
#guard p11amt p11noEng { kind := "car", fuel := .petrol, massKg := 1400, firstRegYear := 2025, newReg := true } == -1

end NoGlobal.Other
