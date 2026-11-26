import NoGlobal.Other
import TaxKernel.Global2

/-!
# NO 2026: engangsavgift på motorvogner (5200)

Stortingsvedtak om engangsavgift på motorvogner mv. for 2026 (FOR-2025-12-18-2755, vedtatt 18.12.2025, kunngjort
22.12.2025; Lovdata text as amended by vedtak 19.6.2026 nr. 1246 in force 1.9.2026), against the 2025 vedtak:
* § 2 (avgiftsgruppe a, every car): 12,71 kr per kg of the egenvekt above 500 kg (2025: 12,44), from 1.1.2026; not
  touched by vedtak 1246 (its note stands under § 3 only).
* § 5 vrakpantavgift, groups a, b, c, g, j: 2 400 kr per vehicle (2025: 2 400).
* § 3 (piston combustion engines), the CO2 and NOx components compared: 2025 a: egenvekt bands 29,85 to 270,34 kr per kg
  above 500 kg, NOx 85,88 kr per mg/km, CO2 bands 1 444,72 to 5 012,88 kr per g/km with deductions below 70 g/km; 2026 a
  from 1.9.2026 (vedtak 1246): 260 kr per kg above 1 200 kg and CO2 per g/km 800 (0-100), 1 600 (101-150), 3 200
  (151-225), 5 000 (above 225), no NOx component; the § 3 text in force 1.1.-31.8.2026 (before vedtak 1246) is not on
  disk. The model charges § 3 in neither year (2025: NOx is not an input): a new car with a combustion engine stays
  listed incomplete, as in 2025.
So the 2026 family is the 2025 rule (electric and hydrogen cars: § 2 + § 5) with 12,71 kr.
-/

namespace NoGlobal.Y2026.Engangs
open TaxKernel TaxKernel.Global NoGlobal.Other

def eng26 : List VehicleTax :=
  p11noEng.map fun r =>
    { r with
        parts := [(.massKg, { steps := [(500, 1271)], den := 100 })],
        statute := "Stortingsvedtak om engangsavgift på motorvogner mv. 2026 (FOR-2025-12-18-2755) § 2 (12,71 kr per kg of egenvekt above 500 kg; § 3 applies only to piston combustion engines), § 5 (vrakpantavgift 2 400 kr) (A)" }

def engF26 : Family :=
  { name := "5200 Engangsavgift på motorvogner (11)", covers := [.useOfGoods],
    run := fun _ g _ => vehicleTaxCharges eng26 g (firstOnly := true) }

def families : List Family := [engF26]

def notes26 (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown "Engangsavgift på motorvogner" eng26 g).isEmpty then ["5200 Engangsavgift på motorvogner: a vehicle lacks an attribute the rate needs (incomplete)"] else [])
  ++ (if g.vehicles.any (fun v => v.newReg && !(eng26.any (·.selects g.year v))) then ["5200 Engangsavgift på motorvogner 2026: a vehicle no rule reaches: new cars with a combustion engine (§ 3: from 1.9.2026 260 kr per kg above 1 200 kg and CO2 800 to 5 000 kr per g/km, no NOx; the January-August 2026 text not read), other groups (incomplete)"] else [])
  ++ (if g.vehicles.any (fun v => v.newReg) then ["5200 engangsavgift: massKg is read as the egenvekt; the bruksfradrag for a used import (§ 4) is not applied"] else [])

-- an electric car of 2 100 kg: 12,71 x 1 600 + 2 400 = 22 736 kr (2025: 12,44 x 1 600 + 2 400 = 22 304)
#guard p11amt eng26 { kind := "car", fuel := .electric, massKg := 2100, firstRegYear := 2026, newReg := true } == 22736
#guard p11amt p11noEng { kind := "car", fuel := .electric, massKg := 2100, firstRegYear := 2025, newReg := true } == 22304
-- at the 500 kg threshold only the vrakpantavgift
#guard p11amt eng26 { kind := "car", fuel := .electric, massKg := 500, firstRegYear := 2026, newReg := true } == 2400
-- a petrol car: no rule (listed), as in 2025
#guard p11amt eng26 { kind := "car", fuel := .petrol, massKg := 1400, firstRegYear := 2026, newReg := true } == -1

end NoGlobal.Y2026.Engangs
