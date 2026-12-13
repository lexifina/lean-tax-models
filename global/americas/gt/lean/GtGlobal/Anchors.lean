import GtGlobal.Consumption
import GtGlobal.Corporate
import GtGlobal.G2Company15

/-!
# GtGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sat_decreto_10-2012_lat_wb20260417.txt (sha256 b8a4d6d1bf008d39, offset 88641), in force: Decreto 10-2012 Ley de Actualización Tributaria, SAT consolidated PDF (portal.sat.gob.gt, an archived copy 17.4.2026, in force 2026): art. 44 monthly scale x 12: "ARTICULO 44. Tipos impositivos y determinación del impuesto. Los tipos impositivos de este régimen aplicables a la renta imponible calculada conforme el artículo anterior, serán los siguientes: Rango de renta Importe fijo Tipo impositivo de imponible mensual Q.0.01 a Q.30,000.00 Q.0.00 5% sobre la renta imponible Q.30,000.01 en adelante Q.1,500.00 7% sobre el excedente de Q.30,000.00". Reviewed. -/
theorem anchor_GtGlobal_Corporate_opcionalArt44 : GtGlobal.Corporate.opcionalArt44.map (fun r => (r.lo, r.base, r.rate)) = [(0, 0, 5 * 100), (12 * 30000, 12 * 1500, 7 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sat_decreto_10-2012_lat_wb20260417.txt (sha256 b8a4d6d1bf008d39, offset 81544), in force: Decreto 10-2012 Ley de Actualización Tributaria, SAT consolidated PDF (portal.sat.gob.gt, an archived copy 17.4.2026, in force 2026): art. 36: "ARTICULO 36. Tipo impositivo en el Régimen Sobre las Utilidades de Actividades Lucrativas. Los contribuyentes inscritos a este régimen aplican a la base imponible determinada el tipo impositivo del veinticinco por ciento (25%).". Reviewed. -/
theorem anchor_GtGlobal_Corporate_regime : GtGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/decreto_32_2001.ocr.txt (sha256 ef8f5a632f4b7e3f, offset 4286), in force: Decreto 27-92 Ley del IVA art. 10 as reformed by Decreto 32-2001 art. 1 (congreso.gob.gt PDF via an archived copy 2025-08-12, OCR text); 12 % in force 2026 (Decreto 10-2012 did not change art. 10): "pagaran el impuesto con una tarifa del doce por ciento (12%) sobre la base imponible". Reviewed.B. -/
theorem anchor_GtGlobal_Consumption_vat : GtGlobal.Consumption.vat.standard = 12 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sat_decreto_10-2012_lat_wb20260417.txt (sha256 b8a4d6d1bf008d39, offset 196320), in force: Decreto 70-94 arts. 10-11 as reformed by Decreto 10-2012 arts. 159-160 (SAT consolidated LAT, an archived copy 17.4.2026, in force 2026): 2.0 % for the current/next model year, 1.8 % ... 0.2 % from nine years and a day (ageFactors = rate / 2.0 % in bp); art. 11: 'El impuesto en ningún caso será menor a doscientos veinte quetzales (Q.220.00).': "1. Del año en curso o del año siguiente 2.0% 2. De un año un día a dos años 1.8% 3. De dos años un día a tres años 1.6% 4. De tres años un día a cuatro años 1.4% 5. De cuatro años un día a cinco años 1.2% 6. De cinco años un día a seis años 1.0% 7. De seis años un día a siete años 0.8% 8. De siete años un día a ocho años 0.6% 9. De ocho años un día a nueve años 0.4% 10. De nueve años un día y más ". Reviewed.B. -/
theorem anchor_GtGlobal_Consumption_gtVeh : (GtGlobal.Consumption.gtVeh.map (·.minAmount)) = [(220 : Int)] ∧ (GtGlobal.Consumption.gtVeh.map (fun t => t.parts.map (fun p => p.2.steps))) = [[[((0 : Int), (2 * 100 : Int))]]] ∧ (GtGlobal.Consumption.gtVeh.map (fun t => t.parts.map (fun p => p.2.den))) = [[(100 * 100 : Int)]] ∧ (GtGlobal.Consumption.gtVeh.map (·.ageFactors)) = [[((0 : Int), (20 * 10000 / 20 : Int)), (1, 18 * 10000 / 20), (2, 16 * 10000 / 20), (3, 14 * 10000 / 20), (4, 12 * 10000 / 20), (5, 10 * 10000 / 20), (6, 8 * 10000 / 20), (7, 6 * 10000 / 20), (8, 4 * 10000 / 20), (9, 2 * 10000 / 20)]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sat_decreto_73-2008_iso_wb20250118.txt (sha256 9f07a63b3bf1eb02, offset 7907), in force: Decreto 73-2008 Ley del Impuesto de Solidaridad art. 8, SAT consolidated PDF (portal.sat.gob.gt, an archived copy 18.1.2025), in force 2026: 1 % = rateNum 1 / rateDen 100: "ARTICULO 8. Tipo impositivo. El tipo impositivo de este impuesto es del uno por ciento (1%).". Reviewed.B. -/
theorem anchor_GtGlobal_G2Company15_levies26 : GtGlobal.G2Company15.levies26.map (fun l => (l.rate.bands.map (·.rateNum), l.rate.rateDen)) = [([1], 100)] := by decide
