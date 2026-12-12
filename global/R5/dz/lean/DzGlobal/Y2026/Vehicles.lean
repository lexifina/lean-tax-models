import DzGlobal.Vehicles

/-!
# Algeria 2026: vignette automobile (قسيمة السيارات, 5200)

Builder 6 (errata reviewer M dz 9). Loi de finances 2026 (Loi n° 25-17 du 14 décembre 2025, JO n° 88 du 31.12.2025,
French text `y2026/workB/fetch/dz/F2025088.pdf.txt`) does not touch Code du timbre arts. 299, 300 (tariff) and 304, but
**art. 50 rewrites art. 302** (exemptions): the six first items "(sans changement)", then "Les véhicules équipés d'une
carburation au Gaz naturel carburant (GNC) ; — Les véhicules électriques et/ou hybrides." The 2025 text's seventh item
(`law/dz_ct2025ar_p42_43_ocr.txt`: vehicles running on liquefied petroleum gas or natural gas) is replaced: from 2026
LPG cars pay the art. 300 tariff; natural-gas, electric and hybrid (incl. plug-in) cars are exempt. Age = 2026 −
`firstRegYear` (the kernel reads the line's year).
-/

namespace DzGlobal.Y2026.Vehicles
open TaxKernel TaxKernel.Global

def ev26 : String := "; 2026: Code du timbre arts. 299, 300, 304 not touched by LF 2026 (Loi 25-17, JO 88 of 31.12.2025; reviewer M, A)"

def vignetteExempt26 : VehicleTax :=
  { name := "قسيمة السيارات (vignette automobile)", kinds := ["car"], fuels := [.cng, .electric, .hybrid, .pluginHybrid], proRata := false,
    statute := "Code du timbre art. 302 as rewritten by LF 2026 (Loi 25-17) art. 50: natural-gas (GNC), electric and/or hybrid vehicles exempt (LPG no longer listed)" }

/-- exemption first (applied with `firstOnly`), then the 2025 art. 300 bands unchanged -/
def vignette26 : List VehicleTax :=
  vignetteExempt26 :: (DzGlobal.vignette.drop 1).map fun t => { t with statute := t.statute ++ ev26 }

def vehicles26 : Family := vehicleTaxFamily "قسيمة السيارات" vignette26 (firstOnly := true)

def unsupported26 (g : CanonGlobal) : List String :=
  vehicleTaxUnknown "قسيمة السيارات" vignette26 g ++ vehicleTaxUnmatched "قسيمة السيارات" vignette26 g
  ++ (if g.vehicles.isEmpty then [] else
      ["vignette: age taken as 2026 − firstRegYear; exempt official, diplomatic, ambulance, fire and disabled persons' vehicles not distinguished"])

private def car (y : Nat) (fuel : String) (hp first : Nat) : CanonGlobal :=
  match Lean.Json.parse ("{\"id\": \"v\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"v\", \"year\": " ++ toString y
      ++ ", \"adults\": [{\"age\": 40, \"wages\": 0}]}, \"assets\": [{\"kind\": \"vehicle\", \"vehicleKind\": \"car\", \"value\": 1000000, \"fiscalHp\": "
      ++ toString hp ++ ", \"fuel\": \"" ++ fuel ++ "\", \"firstRegYear\": " ++ toString first ++ "}]}") with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

-- LPG car, 5 CV, registered 2020: exempt in 2025, 1 500 DA in 2026 (age 6: "3 to 6 years")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (vehicles26.run [] (car 2026 "lpg" 5 2020) []).map (·.due) == [1500]
#guard (DzGlobal.vehicles.run [] (car 2025 "lpg" 5 2020) []).map (·.due) == [0]
-- electric car, 8 CV, registered 2024: 4 000 DA in 2025 (age 1), exempt in 2026; hybrid and plug-in exempt in 2026
#guard (vehicles26.run [] (car 2026 "electric" 8 2024) []).map (·.due) == [0]
#guard (DzGlobal.vehicles.run [] (car 2025 "electric" 8 2024) []).map (·.due) == [4000]
#guard (vehicles26.run [] (car 2026 "hybrid" 8 2024) []).map (·.due) == [0]
#guard (vehicles26.run [] (car 2026 "pluginHybrid" 8 2024) []).map (·.due) == [0]
-- natural gas exempt in both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (vehicles26.run [] (car 2026 "cng" 5 2020) []).map (·.due) == [0]
#guard (DzGlobal.vehicles.run [] (car 2025 "cng" 5 2020) []).map (·.due) == [0]
-- petrol 10 CV registered 2015: 15 000 DA in 2025 (age 10), 10 000 DA in 2026 (age 11): tariff unchanged
#guard (vehicles26.run [] (car 2026 "petrol" 10 2015) []).map (·.due) == [10000]
#guard (DzGlobal.vehicles.run [] (car 2025 "petrol" 10 2015) []).map (·.due) == [15000]
#guard (vehicles26.run [] (car 2026 "petrol" 10 2016) []).map (·.due) == [15000]

end DzGlobal.Y2026.Vehicles
