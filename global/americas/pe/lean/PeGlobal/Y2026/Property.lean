import PeGlobal.Property

/-! # Peru 2026: Impuesto al Patrimonio Vehicular (5200)

D.Leg. 776 arts. 30-33: rate 1 % and the 1,5 % UIT minimum unchanged in law; the UIT moves to S/ 5 500 for 2026
(research pe.json entry 15, B): minimum 82,50, rounded down as the 2025 family (80,25 -> 80). The three-year window
moves with the tax year: vehicles first registered 2023-2025 (2025 family: 2022-2024). -/

namespace PeGlobal.Y2026.Property
open TaxKernel TaxKernel.Global

def vehicular26 : VehicleTax :=
  { PeGlobal.Property.vehicular with
    regFrom := 2023
    regTo := 2025
    minAmount := 82
    statute := "D.Leg. 776 (Ley de Tributación Municipal) arts. 30-33: 1 % of the original value, vehicles up to three years old (2026: first registered 2023-2025), at least 1.5 % of the UIT (S/ 5,500 in 2026: 82.50)" }

def families : List Family := [(vehicleTaxFamily "Impuesto al Patrimonio Vehicular" [vehicular26]).withFamilyId PeGlobal.FamilyIds.fam5200ImpuestoAlPatrimonioVehicular]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vehicular26.minAmount == 82 && PeGlobal.Property.vehicular.minAmount == 80
#guard vehicular26.regFrom == 2023 && vehicular26.regTo == 2025 && PeGlobal.Property.vehicular.regTo == 2024
#guard (families.map (·.name)) == ["5200 Impuesto al Patrimonio Vehicular"]

end PeGlobal.Y2026.Property
