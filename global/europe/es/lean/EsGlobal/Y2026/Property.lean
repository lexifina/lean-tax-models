import EsGlobal.Property

/-!
# ES 2026: IBI (4100): Madrid default + Alicante-province municipalities (builder 2, y2026 S3+)

Sources:
* Madrid default: Ordenanza 9/2025 (BOCM 26.12.2025) art. 3.2: tipo general urbana 0,414 % from 1.1.2026.
  (2025: 0,428 %; source: Ordenanza IBI Madrid BOCM-20241227-61).
  TRLRHL (RDLeg 2/2004) art. 72.1: "El tipo de gravamen mínimo y supletorio será el 0,4 por ciento cuando
  se trate de bienes inmuebles urbanos … y el máximo será el 1,10 por ciento para los urbanos."
* Alicante-province municipalities: SUMA Gestión Tributaria (Diputación Provincial de Alicante) official
  IBI calculator https://www.suma.es/cuerpo_calc_imp.xhtml (queried 2026-11-27), 2026 enacted ordinances.
  grid source.json SHA: dd2bd61 (es_ft_property_suma_ibi_2026_grid/source.json).
  All 14 rates are within the statutory range [0,4 %, 1,10 %] (TRLRHL art. 72.1).
  TRLRHL art. 65: "base imponible … constituida por el valor catastral".
  TRLRHL art. 71.1: "cuota íntegra … resultado de aplicar a la base liquidable el tipo de gravamen".
  TRLRHL art. 72.4 (recargo on empty dwellings), art. 73 (bonificaciones), arts. 66-70 (base liquidable
  reduction): not modelled (grade B). Region field: INE municipality code (5 digits, province 03 = Alicante).
  Madrid minimum remains the fallback; assessed Torrevieja homes use art. 3 of their own ordinance.
-/

namespace EsGlobal.Y2026.Property
open TaxKernel TaxKernel.Global EsGlobal.Property

/-- Madrid default 2026: 0,414 % urban (Ordenanza 9/2025, BOCM 26.12.2025). -/
def ibiMadrid26 (vc : Int) : Int :=
  let c := divR .down (pos vc * 414) 100000
  if c ≤ 6 then 0 else c

/-- Alicante-province municipality rates 2026 (SUMA Gestión Tributaria official calculator, 2026 ordinances).
    Returns (numerator, denominator) so rate = num / (den × 100000); e.g. (400,1) = 0,400 %.
    INE region codes: 03xxx = Alicante province. -/
def ibiTipo26 (region : String) : Option (Int × Int) :=
  match region with
  | "03009" => some (1000, 1)   -- ALCOI: 1,000 % (tipo 1000/100000)
  | "03018" => some (700, 1)    -- ALTEA: 0,700 %
  | "03019" => some (650, 1)    -- ASPE: 0,650 %
  | "03031" => some (820, 1)    -- BENIDORM: 0,820 %
  | "03047" => some (867, 1)    -- CALP: 0,867 %
  | "03063" => some (1050, 1)   -- DÉNIA: 1,050 %
  | "03065" => some (830, 1)    -- ELX: 0,830 %
  | "03066" => some (968, 1)    -- ELDA: 0,968 %
  | "03099" => some (695, 1)    -- ORIHUELA: 0,695 %
  | "03104" => some (970, 1)    -- PETRER: 0,970 %
  | "03121" => some (760, 1)    -- SANTA POLA: 0,760 %
  | "03122" => some (7287, 10)  -- SANT VICENT DEL RASPEIG: 0,7287 %
  | "03133" => some (400, 1)    -- TORREVIEJA: 0,400 %
  | "03140" => some (6632, 10)  -- VILLENA: 0,6632 %
  | _ => none

/-- IBI amount for a known Alicante municipality: (num/den)/100000 × valor catastral, exempt ≤ 6 €. -/
def ibiAmountAlicante26 (vc num den : Int) : Int :=
  let c := divR .down (pos vc * num) (den * 100000)
  if c ≤ 6 then 0 else c

/-- Charge name: include the municipality name where known (from the 2026 rate table). -/
def ibiMunicipalityName (region : String) : String :=
  match region with
  | "03009" => "ALCOI"
  | "03018" => "ALTEA"
  | "03019" => "ASPE"
  | "03031" => "BENIDORM"
  | "03047" => "CALP"
  | "03063" => "DÉNIA"
  | "03065" => "ELX"
  | "03066" => "ELDA"
  | "03099" => "ORIHUELA"
  | "03104" => "PETRER"
  | "03121" => "SANTA POLA"
  | "03122" => "SANT VICENT DEL RASPEIG"
  | "03133" => "TORREVIEJA"
  | "03140" => "VILLENA"
  | _ => "Madrid (default)"

def ibiCharges26 (as : List Asset) : List Charge :=
  (as.zipIdx.filter fun (a, _) => a.kind.isRealEstate).map fun (a, i) =>
    let vc := a.statutoryValue
    if let some localCharge := municipalHomeIbi? 2026 a i then localCharge else
    match ibiTipo26 a.region with
    | some (num, den) =>
      charge .propertyRecurrent
        s!"Impuesto sobre Bienes Inmuebles ({ibiMunicipalityName a.region})"
        vc (fun v => v) (fun v => ibiAmountAlicante26 v num den)
        (event := s!"asset {i + 1}") (level := .local)
        (statute := s!"TRLRHL arts. 65, 71; SUMA Gestión Tributaria 2026 (Alicante prov.): {ibiMunicipalityName a.region} tipo {num}/{den}/100000")
    | none =>
      charge .propertyRecurrent "Impuesto sobre Bienes Inmuebles (Madrid)" vc (fun v => v) (fun v => ibiMadrid26 v)
        (event := s!"asset {i + 1}") (level := .local)
        (statute := "TRLRHL arts. 65, 71; Ordenanza Fiscal IBI Madrid arts. 3.2, 8.2 (Ordenanza 9/2025, BOCM 26.12.2025: 0,414 %)")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4100 IBI (Madrid)", covers := [.propertyRecurrent],
     run := fun args g prev => ibiCharges26 g.assets }]

-- Torrevieja 03133: 0,400 % × 25 000 = 100 (SUMA source)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ibiAmountAlicante26 25000 400 1 == 100
-- Orihuela 03099: 0,695 % × 35 000 = 243.25 → 243 (rounded down)
#guard ibiAmountAlicante26 35000 695 1 == 243
-- Madrid default: 0,414 % × 200 000 = 828
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ibiMadrid26 200000 == 828
-- Madrid default: 0,414 % × 1 500 → 6 (rounds down) → exempt (≤ 6): returns 0
#guard ibiMadrid26 1500 == 0
-- Madrid default art. 3.2: exempt if ≤ 6
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ibiMadrid26 1000 == 0
-- 2025 compat check
#guard ibiMadrid 200000 == 856
-- Sant Vicent del Raspeig: 7287/10/100000 × 10 000 = 72.87 → 72
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ibiAmountAlicante26 10000 7287 10 == 72
-- Villena: 6632/10/100000 × 10 000 = 66.32 → 66
#guard ibiAmountAlicante26 10000 6632 10 == 66

end EsGlobal.Y2026.Property
