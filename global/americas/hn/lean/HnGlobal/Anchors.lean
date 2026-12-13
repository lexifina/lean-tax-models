import HnGlobal.Consumption
import HnGlobal.Corporate
import HnGlobal.Social
import HnGlobal.Y2026.Model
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
/-- law/hn_ley_municipalidades_134-90_gl_d48ba90e.md (sha256 ee8e0958b4d0ee2b, offset 44088), in force: Ley de Municipalidades (Decreto 134-90) art. 76 (Decreto 124-95): cap 3.50 per mille urban = 35/10; exemption a)1 «primeros CIEN MIL LEMPIRAS (L.100,000.00)» of the owner dwelling in municipalities of 300,001+ inhabitants (Distrito Central class); lexifina/honduras-law @d48ba90e; national law, applied by the municipality (default Distrito Central); in force 2026: "aplicando una tarifa de hasta L.3.50 por millar, tratándose de bienes inmuebles urbanos". Reviewed. -/
theorem anchor_HnGlobal_Y2026_bienesInmuebles_o8 : HnGlobal.Y2026.bienesInmuebles.homeExempt = 100000 ∧ HnGlobal.Y2026.bienesInmuebles.maxNum = 35 ∧ HnGlobal.Y2026.bienesInmuebles.maxDen = 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sar_decreto278-2013.txt (sha256 4239128eab926c9a, offset 22029), in force: Decreto 278-2013 art. 15 (reforma art. 22 Decreto 51-2003), SAR copy; 5 % = 500 bp on taxable net income above L 1 000 000, fiscal 2014 onward, no later amendment in the SAR LISR consolidation SAR-007-2025; in force 2026: "pagaran una Aportacién Solidaria del Cinco Por Ciento (5%) que se aplicara sobre el exceso de la renta neta gravable superior a Un Millén de Lempiras (L1,000,000.00), a partir del periodo fiscal 2014 en adelante.". Reviewed. -/
theorem anchor_HnGlobal_Corporate_solidarity_o8 : HnGlobal.Corporate.solidarityRateBp = 500 ∧ HnGlobal.Corporate.solidarityThreshold = 1000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/reglamento_ley_seguro_social_tsc.txt (sha256 219d00ba660ee0cb, offset 11592), in force: Reglamento de Aplicación de la Ley del Seguro Social art. 28 (TSC copy): employer 5 % = 500 bp (EM régimen); Decreto 48-2024 changed only the IVM rates and the ceilings; in force 2026: "aportarán una cotización equivalente al 5% de los salarios de sus trabajadores afectos al régimen obligatorio". Reviewed. -/
theorem anchor_HnGlobal_Social_em_o8 : HnGlobal.Social.em.sched = TaxKernel.Schedule.flat 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/decreto_48-2024_gaceta36545.txt (sha256 4bc70eadd7604a46, offset 4202), in force: Decreto 48-2024 art. 1 (La Gaceta 36,545, 28 May 2024): IVM «tres punto cinco por ciento (3.5%) para el empleador» = 350 bp; in force 2026: "(3.5%) para el empleador". Reviewed. -/
theorem anchor_HnGlobal_Social_ivm_o8 : HnGlobal.Social.ivm.sched = TaxKernel.Schedule.flat 350 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/isv_consolidado_59-2022.txt (sha256 336279720ea1329e, offset 7913), in force: Ley del Impuesto sobre Ventas (Decreto-Ley 24/1963), consolidated text to Decreto 59-2022 (law/isv_consolidado_59-2022): general rate 15 % (the 18 % for alcohol and cigarettes is not anchored here): "La tasa general del impuesto es del quince por ciento (15%) sobre el valor de la base imponible de las importaciones o de la venta de bienes y servicios sujetos al mismo.". Reviewed. -/
theorem anchor_HnGlobal_Consumption_vat : HnGlobal.Consumption.vat.standard = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hn_lisr_dl25_consolidado_sar07-2025_sar_20261127.txt (sha256 9696d2623859bf39, offset 33029), in force: Ley del Impuesto sobre la Renta (Decreto-Ley 25), Texto Consolidado SAR "actualizado hasta el Acuerdo SAR No.07-2025" (22.1.2025), the consolidation sar.gob.hn still publishes (fetched 27.11.2026; copied by A25 from exchange/law/HN + ARCHIVE_INDEX) art. 22 a): personas jurídicas 25 %: "El Impuesto que establece esta Ley, se cobrará a las personas naturales y jurídicas domiciliadas en el país, de acuerdo a las disposiciones siguientes: a) Las personas jurídicas pagarán una tarifa de veinticinco por ciento (25%) sobre el total de la renta neta gravable". Reviewed. -/
theorem anchor_HnGlobal_Corporate_regime_a25 : HnGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hn_lisr_dl25_consolidado_sar07-2025_sar_20261127.txt (sha256 9696d2623859bf39, offset 7600), in force: Ley del Impuesto sobre la Renta (Decreto-Ley 25), Texto Consolidado SAR "actualizado hasta el Acuerdo SAR No.07-2025" (22.1.2025), the consolidation sar.gob.hn still publishes (fetched 27.11.2026; copied by A25 from exchange/law/HN + ARCHIVE_INDEX) art. 5: num. 5) dividendos 10 %, num. 3) compensación por servicios 25 %, num. 7) intereses 10 %, num. 6) regalías 25 %: "Los ingresos brutos obtenidos de fuente hondureña por personas naturales y jurídicas no residentes o no domiciliadas en el país, deben pagar el impuesto de conformidad a los porcentajes que se detallan a continuación: PORCENTAJES DEL IMPUESTO 1) Renta de bienes muebles o inmuebles, exceptuándose los comprendidos en los numerales 5) y 7) de este Artículo……….. ………………………………………………………………………….25% 2) Reg". Reviewed. -/
theorem anchor_HnGlobal_Corporate_wht_a25 : HnGlobal.Corporate.wht.rules.map (·.rateBp) = [10 * 100, 25 * 100, 10 * 100, 25 * 100] := by decide
