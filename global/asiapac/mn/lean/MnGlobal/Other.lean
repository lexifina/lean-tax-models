import MnGlobal.Pit
import TaxKernel.Global2

/-!
# Mongolia 2025 & 2026: other taxes, motor-vehicle taxes (5121/5200) and cited absences

* Payroll tax (OECD 3000): not levied. General Tax Law (Татварын ерөнхий хууль, 2019, lawId=14403; held
  `asiapac/mn/law/mn_general_tax_law_legalinfo14403.html`, SHA-256
  `aaf4801e1ccf28f95e8fdba4bf6447a5e7ae15e2b78b89d1177670c297798c1e`, and `mongolia-law.git` `law/2019/14403`)
  art. 7.2 lists all 30 taxes and charges of Mongolia; no payroll tax is among them (grade A).
* Imported passenger vehicle excise tax (OECD 5121): Law on Excise Tax (Онцгой албан татварын тухай хууль,
  2006-06-29, lawId=434; held `mongolia-law.git` commit `fde23fa3066192315c2731e3d7d18e811278688c`,
  `law/2006/434/zuil-6.md`, SHA-256 `6bc92305bbeeac161a29dbcd03b1399faf6e4349dbede2854b9391ad890f2254`):
  - **art. 6.3** (amended 2017-04-14, unchanged 2025-2026): 20-cell specific MNT table on imported
    conventional ICE passenger cars (`petrol`/`diesel`) by engine displacement (`<=1500`, `1501-2500`,
    `2501-3500`, `3501-4500`, `>=4501` cm³) and age since manufacture (`0-3`, `4-6`, `7-9`, `>=10` years) (grade A).
  - **art. 6.8**: hybrid, LPG and electric cars pay 0-50 % of art. 6.3 as set by the Government (Gov. Res. not read: grade C).
  - **art. 6.10** (added 2026-06-26): +33 % on import customs value exceeding 360,000,000 MNT (flagged in `unsupported` on 2026 cars >360m).
* Annual motor vehicle tax (OECD 5200): Автотээврийн болон өөрөө явагч хэрэгслийн албан татварын хууль
  (Law on Auto Transport and Self-Propelled Vehicles Tax, 1992-12-01, lawId=333; held `mongolia-law.git`
  commit `fde23fa3066192315c2731e3d7d18e811278688c`, `law/1992/333/zuil-4.md` SHA-256
  `10efa74747362226aa1844ac0c4049649b6b82814638c579dedcc369d47563ba`, `zuil-5.md` SHA-256
  `8e8520aaae1db44f4cfff545dde6d6c3144791a7fa75ceb80b4b05043e6e5974`, `zuil-6.md`, `zuil-7.md`):
  - **art. 5.1 & 5.3** (amended 2023-12-07 & 2024-06-05, unchanged 2025-2026): statutory min/max ranges
    for Ulaanbaatar & subordinate cities (passenger cars: `<2001` cm³ 16-96, `2001-3000` cm³ 18-108,
    `>=3001` cm³ 22-132 MNT/cm³; electric cars 0-100,000; 2-wheel motorcycles 2,000-6,000;
    microbuses <=15 seats 35,000-105,000; buses 52,000-156,000 MNT/yr), exact rate set by local Khural.
  - Charged only when `localRates.vehicleTax` is supplied strictly within the art. 5.1 Ulaanbaatar range
    (never clamped, no unverified default); otherwise grade C in `unsupported`.
-/

namespace MnGlobal.Other
open TaxKernel TaxKernel.Global

/-- Law on Excise Tax (2006, lawId=434) art. 6.3: imported conventional ICE passenger car excise (MNT).
Age bands: 0-3, 4-6, 7-9, 10+ years (`when` tests `lo < age ≤ hi`; `-1` = open). -/
def mnCarExciseRules : List VehicleTax :=
  let mk (lo hi : Int) (lbl : String) (b1 b2 b3 b4 b5 : Int) : VehicleTax :=
    { name := s!"Онцгой албан татвар — суудлын автомашин ({lbl})",
      oecd := .excise, occasion := .registration,
      kinds := ["car"], fuels := [.petrol, .diesel],
      when := [(.age, lo, hi)],
      parts := [(.engineCcm, QtyTable.ofCeilings [(1500, b1), (2500, b2), (3500, b3), (4500, b4)] b5)],
      proRata := false, level := .central,
      statute := s!"Law on Excise Tax (2006, lawId=434) art. 6.3 ({lbl}, imported ICE passenger car by cm3 and age)" }
  [mk (-1) 3 "0-3 yr" 750000 2300000 3050000 6850750 14210000,
   mk 3 6 "4-6 yr" 1600000 3200000 4000000 8000000 27200000,
   mk 6 9 "7-9 yr" 3350000 5000000 6700000 10850000 39150000,
   mk 9 (-1) "10+ yr" 10000000 11700000 13350000 17500000 65975000]

def carExciseFam : Family :=
  { name := "5121 imported passenger vehicle excise tax (Law 434 art. 6.3)",
    covers := [.excise],
    run := fun _ g _ => vehicleTaxCharges mnCarExciseRules g true }

/-- Law on Auto Transport and Self-Propelled Vehicles Tax (1992, lawId=333) art. 5.1 statutory min-max range
for Ulaanbaatar (capital & subordinate cities): `(minRate, maxRate, isPerCc, description)`. -/
def mnAnnualVehicleRange (v : Vehicle) : Option (Int × Int × Bool × String) :=
  if v.kind == "car" && v.fuel == .electric then
    some (0, 100000, false, "electric car (Law 333 art. 5.1.11: 0-100,000 MNT/yr in Ulaanbaatar)")
  else if v.kind == "car" && v.engineCcm > 0 then
    if v.engineCcm < 2001 then
      some (16, 96, true, "passenger car <2001 cm3 (Law 333 art. 5.1.3a: 16-96 MNT/cm3 in Ulaanbaatar)")
    else if v.engineCcm < 3001 then
      some (18, 108, true, "passenger car 2001-3000 cm3 (Law 333 art. 5.1.3b: 18-108 MNT/cm3 in Ulaanbaatar)")
    else
      some (22, 132, true, "passenger car >=3001 cm3 (Law 333 art. 5.1.3v: 22-132 MNT/cm3 in Ulaanbaatar)")
  else if v.kind == "motorcycle" then
    some (2000, 6000, false, "2-wheel motorcycle (Law 333 art. 5.1.1: 2,000-6,000 MNT/yr in Ulaanbaatar)")
  else if (v.kind == "van" || v.kind == "microbus") && (v.seats < 0 || v.seats ≤ 15) then
    some (35000, 105000, false, "microbus <=15 seats (Law 333 art. 5.1.4: 35,000-105,000 MNT/yr in Ulaanbaatar)")
  else if v.kind == "bus" then
    some (52000, 156000, false, "bus (Law 333 art. 5.1.5: 52,000-156,000 MNT/yr in Ulaanbaatar)")
  else none

def mnAnnualVehicleCharges (g : CanonGlobal) : List Charge :=
  match localEntry? (localRatesJson g) "vehicleTax" with
  | some (some r) =>
      g.vehicles.zipIdx.filterMap fun (v, k) =>
        match mnAnnualVehicleRange v with
        | some (lo, hi, perCc, desc) =>
            if lo * r.den ≤ r.num && r.num ≤ hi * r.den then
              let m : Int := min 12 (max 0 (v.months : Int))
              let base := if perCc then v.engineCcm else 1
              let due := if perCc then divR .down (v.engineCcm * r.num * m) (r.den * 12)
                         else divR .down (r.num * m) (r.den * 12)
              let unitLbl := if perCc then "MNT/cm3" else "MNT/yr"
              some (charge .useOfGoods "Автотээврийн хэрэгслийн албан татвар (Khural rate)" base id (fun _ => due)
                (event := s!"vehicle {k + 1} ({v.source})") (level := .local) (bearer := .entity)
                (statute := s!"Law on Auto Transport and Self-Propelled Vehicles Tax (1992, lawId=333) arts. 4, 5.1, 5.3: {r.text} {unitLbl} (localRates.vehicleTax within {desc})"))
            else none
        | none => none
  | _ => []

def annualVehicleFam : Family :=
  { name := "5200 annual motor vehicle tax (Law 333 art. 5.1, Khural rate)",
    covers := [.useOfGoods],
    run := fun _ g _ => mnAnnualVehicleCharges g }

def families : List Family := [carExciseFam, annualVehicleFam]

def absent : List Absent :=
  [{ oecd := .payroll, why := "Payroll taxes: not levied in 2025-2026. General Tax Law (Татварын ерөнхий хууль, 2019, lawId=14403) art. 7.2 lists all 30 taxes and charges of Mongolia; no payroll tax is among them (grade A)" }]

def notes : List String := ["MN Other: payroll tax absent (General Tax Law art. 7.2, A); imported ICE passenger car excise modelled (Law 434 art. 6.3, A); annual vehicle tax (Law 333 arts. 5.1, 5.3) requires localRates.vehicleTax within UB Khural statutory range (C without input)"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  let vs := g.vehicles
  if vs.isEmpty then [] else
  let lr := localEntry? (localRatesJson g) "vehicleTax"
  let annualNotes := vs.zipIdx.filterMap fun (v, k) =>
    match mnAnnualVehicleRange v with
    | none =>
        some s!"5200 annual vehicle tax (Law 333 art. 5.1): vehicle {k + 1} ({v.source}, {v.kind}) lacks engineCcm or is outside modelled Ulaanbaatar classes (grade C)"
    | some (lo, hi, perCc, desc) =>
        let unitLbl := if perCc then "MNT/cm3" else "MNT/yr"
        match lr with
        | none => some s!"5200 annual vehicle tax ({desc}, art. 5.3 local Khural rate): localRates.vehicleTax not given; UB Khural 2025-2026 resolution not read (grade C)"
        | some none => some s!"5200 annual vehicle tax ({desc}): localRates.vehicleTax unreadable (grade C)"
        | some (some r) =>
            if lo * r.den ≤ r.num && r.num ≤ hi * r.den then none
            else some s!"5200 annual vehicle tax ({desc}): localRates.vehicleTax = {r.text} {unitLbl} outside statutory range {lo}-{hi} {unitLbl} (grade C, not clamped)"
  let exciseUnknown := vehicleTaxUnknown "imported passenger car excise (Law 434 art. 6.3)" mnCarExciseRules g
  let exciseScope := vs.zipIdx.flatMap fun (v, k) =>
    if !v.newReg || v.kind != "car" then [] else
    (if v.fuel == .hybrid || v.fuel == .pluginHybrid || v.fuel == .lpg || v.fuel == .electric then
      [s!"5121 vehicle {k + 1} ({v.source}): Law on Excise Tax art. 6.8 sets 0-50 % of art. 6.3 for hybrid/LPG/electric cars by Government resolution (not read, grade C)"] else [])
    ++ (if v.fuel == .unknown then
      [s!"5121 vehicle {k + 1} ({v.source}): imported passenger car excise (Law 434 art. 6.3 vs art. 6.8) requires fuel (petrol/diesel vs hybrid/lpg/electric; grade C)"] else [])
    ++ (if g.year == 2026 && v.value > 360000000 then
      [s!"5121 vehicle {k + 1} ({v.source}): Law on Excise Tax art. 6.10 (added 2026-06-26) levies +33 % on import customs value above 360,000,000 MNT; customs valuation and effective date not modelled on 2026"] else [])
  annualNotes ++ exciseUnknown ++ exciseScope

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 1
-- Law 434 art. 6.3 boundary checks: 1500 cc 0-3 yr = 750,000; 2500 cc 4-6 yr = 3,200,000; 3500 cc 7-9 yr = 6,700,000; 4501 cc 10+ yr = 65,975,000
#guard (vehicleTaxCharges mnCarExciseRules { id := "t", year := 2025, household := { id := "t" }, assets := [{ kind := .vehicle, value := 50000000 }], raw := (Lean.Json.parse "{\"assets\":[{\"kind\":\"vehicle\",\"value\":50000000,\"vehicleKind\":\"car\",\"engineCcm\":1500,\"fuel\":\"petrol\",\"firstRegYear\":2025,\"registeredThisYear\":true}]}").toOption.getD Lean.Json.null } true).map (·.due) == [750000]
#guard (vehicleTaxCharges mnCarExciseRules { id := "t", year := 2026, household := { id := "t" }, assets := [{ kind := .vehicle, value := 80000000 }], raw := (Lean.Json.parse "{\"assets\":[{\"kind\":\"vehicle\",\"value\":80000000,\"vehicleKind\":\"car\",\"engineCcm\":2500,\"fuel\":\"diesel\",\"firstRegYear\":2021,\"registeredThisYear\":true}]}").toOption.getD Lean.Json.null } true).map (·.due) == [3200000]
#guard (vehicleTaxCharges mnCarExciseRules { id := "t", year := 2025, household := { id := "t" }, assets := [{ kind := .vehicle, value := 100000000 }], raw := (Lean.Json.parse "{\"assets\":[{\"kind\":\"vehicle\",\"value\":100000000,\"vehicleKind\":\"car\",\"engineCcm\":4501,\"fuel\":\"petrol\",\"firstRegYear\":2015,\"registeredThisYear\":true}]}").toOption.getD Lean.Json.null } true).map (·.due) == [65975000]
-- Hybrid excluded (art. 6.8 Gov. Res. not read)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (vehicleTaxCharges mnCarExciseRules { id := "t", year := 2025, household := { id := "t" }, assets := [{ kind := .vehicle, value := 50000000 }], raw := (Lean.Json.parse "{\"assets\":[{\"kind\":\"vehicle\",\"value\":50000000,\"vehicleKind\":\"car\",\"engineCcm\":1800,\"fuel\":\"hybrid\",\"firstRegYear\":2025,\"registeredThisYear\":true}]}").toOption.getD Lean.Json.null } true).length == 0
-- Annual vehicle tax with localRates.vehicleTax inside vs outside UB art. 5.1 range (16-96 MNT/cc for <2001 cc)
#guard (mnAnnualVehicleCharges { id := "t", year := 2025, household := { id := "t" }, assets := [{ kind := .vehicle, value := 30000000 }], raw := (Lean.Json.parse "{\"assets\":[{\"kind\":\"vehicle\",\"value\":30000000,\"vehicleKind\":\"car\",\"engineCcm\":2000,\"fuel\":\"petrol\"}],\"localRates\":{\"vehicleTax\":72}}").toOption.getD Lean.Json.null }).map (·.due) == [144000]
#guard (mnAnnualVehicleCharges { id := "t", year := 2025, household := { id := "t" }, assets := [{ kind := .vehicle, value := 30000000 }], raw := (Lean.Json.parse "{\"assets\":[{\"kind\":\"vehicle\",\"value\":30000000,\"vehicleKind\":\"car\",\"engineCcm\":2000,\"fuel\":\"petrol\"}],\"localRates\":{\"vehicleTax\":100}}").toOption.getD Lean.Json.null }).length == 0
#guard (mnAnnualVehicleCharges { id := "t", year := 2026, household := { id := "t" }, assets := [{ kind := .vehicle, value := 80000000 }], raw := (Lean.Json.parse "{\"assets\":[{\"kind\":\"vehicle\",\"value\":80000000,\"vehicleKind\":\"car\",\"fuel\":\"electric\"}],\"localRates\":{\"vehicleTax\":50000}}").toOption.getD Lean.Json.null }).map (·.due) == [50000]

end MnGlobal.Other
