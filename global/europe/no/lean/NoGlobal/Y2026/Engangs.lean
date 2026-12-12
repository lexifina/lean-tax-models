import NoGlobal.Other
import TaxKernel.Global2

/-!
# NO 2026: engangsavgift på motorvogner (5200), builder B16 (research no 7, A)

Stortingsvedtak om engangsavgift på motorvogner mv. for 2026 (FOR-2025-12-18-2755, vedtatt 18.12.2025, kunngjort
22.12.2025; Lovdata text as amended by vedtak 19.6.2026 nr. 1246 in force 1.9.2026, `y2026/research/src/no/
stv_2025-12-18-2755.html`), against the 2025 vedtak (`europe/no/law/stv_engangs2025.html`):
* § 2 (avgiftsgruppe a, every car): 12,71 kr per kg of the egenvekt above 500 kg (2025: 12,44), from 1.1.2026; not
  touched by vedtak 1246 (its note stands under § 3 only).
* § 5 vrakpantavgift, groups a, b, c, g, j: 2 400 kr per vehicle (2025: 2 400).
* Original § 3(a) applies throughout 2026: 260 kr per kg above 1 200 kg and marginal CO₂ per g/km 800 (0–100),
  1 600 (101–150), 3 200 (151–225), 5 000 (above 225), with no NOₓ component. The September amendment changes § 3(b)(2), not § 3(a).
* Verified ordinary class-2 piston-engined vans use § 3(b) instead of §§ 2 and 3(a): 30 kr/kg above 1 200 kg, and CO₂ rates
  300 (0–100), 600 (101–150) and 1 200 (above 150); from 1 September the first band is 450 kr/g. Section 5 still applies.
The ordinary factory-new petrol and diesel calculation requires verified registration and approved technical data.
Electric and hydrogen cars remain on § 2 + § 5 only.
-/

namespace NoGlobal.Y2026.Engangs
open TaxKernel TaxKernel.Global NoGlobal.Other

def eng26 : List VehicleTax :=
  p11noEng.map fun r =>
    { r with
        parts := [(.massKg, { steps := [(500, 1271)], den := 100 })],
        statute := "Stortingsvedtak om engangsavgift på motorvogner mv. 2026 (FOR-2025-12-18-2755) § 2 (12,71 kr per kg of egenvekt above 500 kg; § 3 applies only to piston combustion engines), § 5 (vrakpantavgift 2 400 kr) (research no 7, A; builder B16)" }

def engF26 : Family :=
  { name := "5200 Engangsavgift på motorvogner (pass 11)", covers := [.useOfGoods],
    run := fun _ g _ => registrationCharges eng26 g }

def families : List Family := [engF26]

def notes26 (g : CanonGlobal) : List String :=
  (if !(vehicleTaxUnknown "Engangsavgift på motorvogner" eng26 g).isEmpty then ["5200 Engangsavgift på motorvogner: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if hasUncomputedRegistration eng26 g then ["5200 Engangsavgift på motorvogner: ordinary new combustion cars need verified registration and approved weight and CO₂; other groups or special cases may not be covered (grade C)"] else [])
  ++ (if hasLegacyRegistration g then ["5200 engangsavgift: massKg is read as the egenvekt; the bruksfradrag for a used import (§ 4) is not applied"] else [])

-- an electric car of 2 100 kg: 12,71 x 1 600 + 2 400 = 22 736 kr (2025: 12,44 x 1 600 + 2 400 = 22 304)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p11amt eng26 { kind := "car", fuel := .electric, massKg := 2100, firstRegYear := 2026, newReg := true } == 22736
#guard p11amt p11noEng { kind := "car", fuel := .electric, massKg := 2100, firstRegYear := 2025, newReg := true } == 22304
-- at the 500 kg threshold only the vrakpantavgift
#guard p11amt eng26 { kind := "car", fuel := .electric, massKg := 500, firstRegYear := 2026, newReg := true } == 2400
-- a petrol car: no rule (listed), as in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p11amt eng26 { kind := "car", fuel := .petrol, massKg := 1400, firstRegYear := 2026, newReg := true } == -1

end NoGlobal.Y2026.Engangs
