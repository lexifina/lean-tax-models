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


-- O2C pins (13 Dec 2026): each 2026 rate of ibiTipo26 through ibiAmountAlicante26, at the SUMA official
-- calculator case (grids/es_ft_property_suma_ibi_2026_grid/cases_dev.jsonl, queried 2026-11-27, bonificación 0 %).
-- Expected = floor(base × tipo/100): the calculator prints cents; the model rounds down to whole euros (TRLRHL art. 71.1).
-- ALCOI 03009: "aplicando el tipo impositivo aprobado por el Ayuntamiento del 1 , es de 24854,29 €" (e00060, sha256 6156d272adfc); 2485429 × 1 % = 24854,29 → 24854
-- provenance: official-example (SUMA Gestión Tributaria IBI calculator, case e00060)
#guard (ibiTipo26 "03009").map (fun (n, d) => ibiAmountAlicante26 2485429 n d) == some 24854
-- ALTEA 03018: "aplicando el tipo impositivo aprobado por el Ayuntamiento del 0,7 , es de 11700,56 €" (e00277, sha256 92f1909be6f1); 1671509 × 0,7 % = 11700,56 → 11700
-- provenance: official-example (SUMA Gestión Tributaria IBI calculator, case e00277)
#guard (ibiTipo26 "03018").map (fun (n, d) => ibiAmountAlicante26 1671509 n d) == some 11700
-- ASPE 03019: "aplicando el tipo impositivo aprobado por el Ayuntamiento del 0,65 , es de 7479,42 €" (e00209, sha256 b960f991300d); 1150680 × 0,65 % = 7479,42 → 7479
-- provenance: official-example (SUMA Gestión Tributaria IBI calculator, case e00209)
#guard (ibiTipo26 "03019").map (fun (n, d) => ibiAmountAlicante26 1150680 n d) == some 7479
-- BENIDORM 03031: "aplicando el tipo impositivo aprobado por el Ayuntamiento del 0,82 , es de 20054,95 €" (e00255, sha256 10e12da09290); 2445726 × 0,82 % = 20054,95 → 20054
-- provenance: official-example (SUMA Gestión Tributaria IBI calculator, case e00255)
#guard (ibiTipo26 "03031").map (fun (n, d) => ibiAmountAlicante26 2445726 n d) == some 20054
-- CALP 03047: "aplicando el tipo impositivo aprobado por el Ayuntamiento del 0,867 , es de 13912,57 €" (e00138, sha256 b9a85c4cf6ad); 1604679 × 0,867 % = 13912,57 → 13912
-- provenance: official-example (SUMA Gestión Tributaria IBI calculator, case e00138)
#guard (ibiTipo26 "03047").map (fun (n, d) => ibiAmountAlicante26 1604679 n d) == some 13912
-- DÉNIA 03063: "aplicando el tipo impositivo aprobado por el Ayuntamiento del 1,05 , es de 24201,04 €" (e00035, sha256 3736d8757c9a); 2304861 × 1,05 % = 24201,04 → 24201
-- provenance: official-example (SUMA Gestión Tributaria IBI calculator, case e00035)
#guard (ibiTipo26 "03063").map (fun (n, d) => ibiAmountAlicante26 2304861 n d) == some 24201
-- ELX 03065: "aplicando el tipo impositivo aprobado por el Ayuntamiento del 0,83 , es de 18444,71 €" (e00070, sha256 abba2104b2d5); 2222254 × 0,83 % = 18444,71 → 18444
-- provenance: official-example (SUMA Gestión Tributaria IBI calculator, case e00070)
#guard (ibiTipo26 "03065").map (fun (n, d) => ibiAmountAlicante26 2222254 n d) == some 18444
-- ELDA 03066: "aplicando el tipo impositivo aprobado por el Ayuntamiento del 0,968 , es de 12497,88 €" (e00243, sha256 e818021f3bf7); 1291103 × 0,968 % = 12497,88 → 12497
-- provenance: official-example (SUMA Gestión Tributaria IBI calculator, case e00243)
#guard (ibiTipo26 "03066").map (fun (n, d) => ibiAmountAlicante26 1291103 n d) == some 12497
-- ORIHUELA 03099: "aplicando el tipo impositivo aprobado por el Ayuntamiento del 0,695 , es de 10433,11 €" (e00198, sha256 3cd0030efe04); 1501167 × 0,695 % = 10433,11 → 10433
-- provenance: official-example (SUMA Gestión Tributaria IBI calculator, case e00198)
#guard (ibiTipo26 "03099").map (fun (n, d) => ibiAmountAlicante26 1501167 n d) == some 10433
-- PETRER 03104: "aplicando el tipo impositivo aprobado por el Ayuntamiento del 0,97 , es de 20901,82 €" (e00094, sha256 c2d5e52d8154); 2154827 × 0,97 % = 20901,82 → 20901
-- provenance: official-example (SUMA Gestión Tributaria IBI calculator, case e00094)
#guard (ibiTipo26 "03104").map (fun (n, d) => ibiAmountAlicante26 2154827 n d) == some 20901
-- SANTA POLA 03121: "aplicando el tipo impositivo aprobado por el Ayuntamiento del 0,76 , es de 16745 €" (e00037, sha256 39c8bc723feb); 2203290 × 0,76 % = 16745 → 16745
-- provenance: official-example (SUMA Gestión Tributaria IBI calculator, case e00037)
#guard (ibiTipo26 "03121").map (fun (n, d) => ibiAmountAlicante26 2203290 n d) == some 16745
-- SANT VICENT DEL RASPEIG 03122: "aplicando el tipo impositivo aprobado por el Ayuntamiento del 0,7287 , es de 15713,34 €" (e00272, sha256 c49d81b3cddc); 2156352 × 0,7287 % = 15713,34 → 15713
-- provenance: official-example (SUMA Gestión Tributaria IBI calculator, case e00272)
#guard (ibiTipo26 "03122").map (fun (n, d) => ibiAmountAlicante26 2156352 n d) == some 15713
-- TORREVIEJA 03133: "aplicando el tipo impositivo aprobado por el Ayuntamiento del 0,4 , es de 6177,83 €" (e00183, sha256 b45873185373); 1544458 × 0,4 % = 6177,83 → 6177
-- provenance: official-example (SUMA Gestión Tributaria IBI calculator, case e00183)
#guard (ibiTipo26 "03133").map (fun (n, d) => ibiAmountAlicante26 1544458 n d) == some 6177
-- VILLENA 03140: "aplicando el tipo impositivo aprobado por el Ayuntamiento del 0,6632 , es de 8366,85 €" (e00092, sha256 80888116a706); 1261588 × 0,6632 % = 8366,85 → 8366
-- provenance: official-example (SUMA Gestión Tributaria IBI calculator, case e00092)
#guard (ibiTipo26 "03140").map (fun (n, d) => ibiAmountAlicante26 1261588 n d) == some 8366

end EsGlobal.Y2026.Property
