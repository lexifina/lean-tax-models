import HnGlobal.Consumption
import HnGlobal.Y2026.Pit

/-!
# HnGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sar_acuerdo01-2026_gaceta37051_20261211.txt (sha256 2a760be743fd5ff3, offset 6950), in force: Acuerdo SAR-01-2026 (La Gaceta No. 37,051, 23 January 2026; sar.gob.hn download), LISR art. 22 b) tabla progresiva for fiscal year 2026: exentos to L 228,324.32, 15 % from 228,324.33, 20 % from 348,154.11, 25 % from 809,660.76 (bands in centavos at each 'Desde' less one centavo): "Exentos L 0.01 L228,324.32 15% L228,324.33 L348,154.10 20% L348,154.11 L809,660.75 CONSIDERANDO: Que de conformidad al artículo 149 25% L809,660.76 en adelante". Reviewed. -/
theorem anchor_HnGlobal_Y2026_tabla2026 : HnGlobal.Y2026.tabla2026 = TaxKernel.Schedule.ofList [(0, 0), (22832432, 15 * 100), (34815410, 20 * 100), (80966075, 25 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/isv_consolidado_59-2022.txt (sha256 336279720ea1329e, offset 7913), in force: Ley del Impuesto sobre Ventas (Decreto-Ley 24/1963), consolidated text to Decreto 59-2022 (law/isv_consolidado_59-2022): general rate 15 % (the 18 % for alcohol and cigarettes is not anchored here): "La tasa general del impuesto es del quince por ciento (15%) sobre el valor de la base imponible de las importaciones o de la venta de bienes y servicios sujetos al mismo.". Reviewed. -/
theorem anchor_HnGlobal_Consumption_vat : HnGlobal.Consumption.vat.standard = 15 * 100 := by decide
