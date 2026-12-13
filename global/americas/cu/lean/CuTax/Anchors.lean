import CuTax.Basic

/-!
# CuTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cu_ley113_concordada_goc-2026-es1_20260112_20261127.txt (sha256 2af3502720113143, offset 19590), in force: Ley 113 "Del Sistema Tributario", texto concordado, Gaceta Oficial edición especial 1 de 12.01.2026 (GOC-2026-ES1, parlamentocubano.gob.cu; copied by A25 from exchange/law/CU + ARCHIVE_INDEX) art. 22: 39 120.00 CUP: "Se establece como mínimo exento anual sobre los ingresos gravados que conforman la base imponible de este Impuesto, la cuantía de treinta y nueve mil ciento veinte pesos cubanos (39 120.00 CUP)". Reviewed. -/
theorem anchor_CuTax_minimoExento_a25 : CuTax.minimoExento = 39120 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cu_ley113_concordada_goc-2026-es1_20260112_20261127.txt (sha256 2af3502720113143, offset 20747), in force: Ley 113 "Del Sistema Tributario", texto concordado, Gaceta Oficial edición especial 1 de 12.01.2026 (GOC-2026-ES1, parlamentocubano.gob.cu; copied by A25 from exchange/law/CU + ARCHIVE_INDEX) art. 26.1: 15 % to 10 000, 20 % to 20 000, 30 % to 30 000, 40 % to 50 000, 50 % above: "la siguiente escala progresiva expresada en CUP: UM: Pesos Ingresos imponibles anuales Tipo impositivo Hasta 10 000.00 15 % El exceso de 10 000.00 hasta 20 000.00 20 % El exceso de 20 000.00 hasta 30 000.00 30 % El exceso de 30 000.00 hasta 50 000.00 40 % El exceso de 50 000.00 50 %". Reviewed. -/
theorem anchor_CuTax_sched_a25 : CuTax.sched = TaxKernel.Schedule.ofList [(0, 15 * 100), (10000, 20 * 100), (20000, 30 * 100), (30000, 40 * 100), (50000, 50 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cu_ley181_2025_presupuesto2026_goc-2025-o99_20261127.txt (sha256 18df7f3db0e94cce, offset 19390), in force: Ley 181/2025 del Presupuesto del Estado para el año 2026, Gaceta Oficial GOC-2025-O99 de 29.12.2025 (mfp.gob.cu; copied by A25 from exchange/law/CU + ARCHIVE_INDEX) art. 20.3: Contribución Especial a la Seguridad Social 5 % to 15 000 a month, 10 % above (20 000 a month: 750 + 500): "3. A los efectos del pago de la Contribución Especial a la Seguridad Social se esta- blece como tipo impositivo un cinco por ciento (5 %) por los ingresos de hasta quince mil pesos mensuales; por el exceso de quince mil pesos mensuales se aplica un tipo im- positivo del diez por ciento (10 %)". Reviewed. -/
theorem anchor_CuTax_cessMonth_a25 : CuTax.cessMonth 20000 = 15000 * 5 / 100 + 5000 * 10 / 100 ∧ CuTax.cessMonth 12000 = 12000 * 5 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cu_ley181_2025_presupuesto2026_goc-2025-o99_20261127.txt (sha256 18df7f3db0e94cce, offset 19390), in force: Ley 181/2025 del Presupuesto del Estado para el año 2026, Gaceta Oficial GOC-2025-O99 de 29.12.2025 (mfp.gob.cu; copied by A25 from exchange/law/CU + ARCHIVE_INDEX) art. 20.3 on twelve equal months (240 000 a year: 9 000 + 6 000): "3. A los efectos del pago de la Contribución Especial a la Seguridad Social se esta- blece como tipo impositivo un cinco por ciento (5 %) por los ingresos de hasta quince mil pesos mensuales; por el exceso de quince mil pesos mensuales se aplica un tipo im- positivo del diez por ciento (10 %)". Reviewed. -/
theorem anchor_CuTax_cessAnnual_a25 : CuTax.cessAnnual 240000 = 180000 * 5 / 100 + 60000 * 10 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cu_res41_2023_mfp_goc90-2023_20261212.txt (sha256 5b3cbce784907386, offset 33858), in force: Resolución MFP 41/2023 apartado TERCERO, Gaceta Oficial GOC-2023-O90 Extraordinaria 20 (monthly scale, x12 in model); not repealed by Ley 181/2025 (art. 51.1 keeps the wage PIT); applied 2026: "Ingresos mensuales Tipo Impositivo Hasta 3 260.00 Exento El exceso de 3 260.00 hasta 9 510.00 3% El exceso de 9 510.00 hasta 15 000.00 5% El exceso de 15 000.00 hasta 20 000.00 7.5 % El exceso de 20 000.00 hasta 25 000.00 10 % El exceso de 25 000.00 hasta 30 000.00 15 % El exceso de 30 000.00 20 %". Reviewed. -/
theorem anchor_O3_CuWageSched : CuTax.wageSched = TaxKernel.Schedule.ofList [(0, 0), (39120, 300), (114120, 500), (180000, 750), (240000, 1000), (300000, 1500), (360000, 2000)] := by decide
