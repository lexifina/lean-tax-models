import UyTax.Basic

/-!
# UyTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/todgi_t7_2024.txt (sha256 6cc8b1b1ef27d54b, offset 103581), in force: Texto Ordenado 2023 (Decreto 101/024) Título 7 IRPF, IMPO (impo.com.uy/bases/todgi-2023/7-2024, integrated text including Ley 20.446 of 16.12.2025), art. 49 (deductions) child deduction 20 BPC a year: "de hijos menores de edad a cargo del contribuyente 20 BPC (veinte Bases de Prestaciones y Contribuciones) anuales por hijo.". Reviewed. -/
theorem anchor_UyTax_childDeductionBPC : UyTax.childDeductionBPC = 20 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/todgi_t7_2024.txt (sha256 6cc8b1b1ef27d54b, offset 107340), in force: Texto Ordenado 2023 (Decreto 101/024) Título 7 IRPF, IMPO (impo.com.uy/bases/todgi-2023/7-2024, integrated text including Ley 20.446 of 16.12.2025), art. 49 penúltimo inciso: 14 % up to 180 BPC, 8 % otherwise: "la tasa del 14% (catorce por ciento) si sus ingresos nominales anuales son iguales o inferiores a 180 BPC (ciento ochenta Bases de Prestaciones y Contribuciones) y la tasa de 8% (ocho por ciento) para los restantes casos.". Reviewed. -/
theorem anchor_UyTax_deductionRateLow : UyTax.deductionRateLow = 14 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/todgi_t7_2024.txt (sha256 6cc8b1b1ef27d54b, offset 107340), in force: Texto Ordenado 2023 (Decreto 101/024) Título 7 IRPF, IMPO (impo.com.uy/bases/todgi-2023/7-2024, integrated text including Ley 20.446 of 16.12.2025), art. 49 penúltimo inciso: 8 % above 180 BPC: "la tasa del 14% (catorce por ciento) si sus ingresos nominales anuales son iguales o inferiores a 180 BPC (ciento ochenta Bases de Prestaciones y Contribuciones) y la tasa de 8% (ocho por ciento) para los restantes casos.". Reviewed. -/
theorem anchor_UyTax_deductionRateHigh : UyTax.deductionRateHigh = 8 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/todgi_t7_2024.txt (sha256 6cc8b1b1ef27d54b, offset 107340), in force: Texto Ordenado 2023 (Decreto 101/024) Título 7 IRPF, IMPO (impo.com.uy/bases/todgi-2023/7-2024, integrated text including Ley 20.446 of 16.12.2025), art. 49 penúltimo inciso: limit 180 BPC: "la tasa del 14% (catorce por ciento) si sus ingresos nominales anuales son iguales o inferiores a 180 BPC (ciento ochenta Bases de Prestaciones y Contribuciones) y la tasa de 8% (ocho por ciento) para los restantes casos.". Reviewed. -/
theorem anchor_UyTax_deductionRateLimitBPC : UyTax.deductionRateLimitBPC = 180 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/todgi_t7_2024.txt (sha256 6cc8b1b1ef27d54b, offset 96207), in force: Texto Ordenado 2023 (Decreto 101/024) Título 7 IRPF, IMPO (impo.com.uy/bases/todgi-2023/7-2024, integrated text including Ley 20.446 of 16.12.2025), art. 45: 30 % of receipts as expenses (independent services): "se deducirá del monto total de los ingresos un 30% (treinta por ciento) en concepto de gastos". Reviewed. -/
theorem anchor_UyTax_selfEmployedExpenseRate : UyTax.selfEmployedExpenseRate = 30 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/todgi_t7_2024.txt (sha256 6cc8b1b1ef27d54b, offset 66666), in force: Texto Ordenado 2023 (Decreto 101/024) Título 7 IRPF, IMPO (impo.com.uy/bases/todgi-2023/7-2024, integrated text including Ley 20.446 of 16.12.2025), art. 37 B as substituted by Ley 20.446 art. 653 num. 6 (D.O. 8.1.2026): IRAE dividends 7 %: "B) Otras Rentas: Tasa Dividendos o utilidades pagados o acreditados por contribuyentes del Impuesto a la Renta de las Actividades Económicas (IRAE) originados en las rentas a que refiere el apartado i) del literal C) del artículo 38 de este Título y los dividendos o utilidades fictos a que refiere el articulo 19 de este Titulo 7 % Rendimientos derivados de derechos de autor sobre obras literarias,". Reviewed. -/
theorem anchor_UyTax_dividendRate : UyTax.dividendRate = 7 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/todgi_t7_2024.txt (sha256 6cc8b1b1ef27d54b, offset 66666), in force: Texto Ordenado 2023 (Decreto 101/024) Título 7 IRPF, IMPO (impo.com.uy/bases/todgi-2023/7-2024, integrated text including Ley 20.446 of 16.12.2025), art. 37 B as substituted by Ley 20.446 art. 653 num. 6 (D.O. 8.1.2026): restantes rentas 12 %: "B) Otras Rentas: Tasa Dividendos o utilidades pagados o acreditados por contribuyentes del Impuesto a la Renta de las Actividades Económicas (IRAE) originados en las rentas a que refiere el apartado i) del literal C) del artículo 38 de este Título y los dividendos o utilidades fictos a que refiere el articulo 19 de este Titulo 7 % Rendimientos derivados de derechos de autor sobre obras literarias,". Reviewed. -/
theorem anchor_UyTax_otherCapitalRate : UyTax.otherCapitalRate = 12 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dgi_bpc.html (sha256 823da4b416877417, offset 29626), in force: DGI table of BPC values: Decreto 11/026 of 20.1.2026, BPC $ 6.864 from 1.1.2026: "Decreto Nº 11/026 de 20.01.026&nbsp;</td><td data-title="Monto ($)">6.864</td><td data-title="Vigencia">01.01.026". Reviewed. -/
theorem anchor_UyTax_bpc26 : UyTax.bpc26 = 6864 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/impo_ley16713.txt (sha256 e5cb22d3e638b7c0, offset 198040), in force: Ley 16.713 art. 181 (IMPO text): personal pension contribution (montepío) 15 %: "Artículo 181 (Incremento de la tasa de aporte patronal). A partir de la vigencia de la presente Ley la tasa de aportación personal jubilatoria (montepío) sobre todas las asignaciones computables gravadas por las contribuciones especiales de seguridad social, en actividades amparadas por el Banco de Previsión Social, incluídas las rurales a que se refiere la ley 15.852, de 24 de diciembre de 1986, ". Reviewed. -/
theorem anchor_UyTax_montepioRate : UyTax.montepioRate = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bps_tasas_fonasa_10314.txt (sha256 d8a9b2c4a01ef6f8, offset 6058), in force: Banco de Previsión Social, Tasas Fonasa (bps.gub.uy page 10314, Ley 18.211 arts. 61 and 66): personal 3 % up to 2,5 BPC (+2 % spouse), above 2,5 BPC 4,5 % without and 6 % with children (+2 % spouse: 6,5 / 8 %); employer 5 %: "Remuneración hasta 2,5 BPC Aporte personal segun situación familiar para remuneraciones hasta 2,5 BPC Situación familiar Aporte básico Aporte adicional Total Sin cónyuge o concubino sin hijos 3 % 0 % 3 % Sin cónyuge o concubino con hijos 3 % 0 % 3 % Con cónyuge o concubino* sin hijos 3 % 2 % 5 % Con cónyuge o concubino* con hijos 3 % 2 % 5 % Remuneración mayor a 2,5 BPC Aporte personal segun situa". Reviewed. -/
theorem anchor_UyTax_fonasaChildren : UyTax.fonasaChildren = 6 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bps_tasas_fonasa_10314.txt (sha256 d8a9b2c4a01ef6f8, offset 6058), in force: Banco de Previsión Social, Tasas Fonasa (bps.gub.uy page 10314, Ley 18.211 arts. 61 and 66): personal 3 % up to 2,5 BPC (+2 % spouse), above 2,5 BPC 4,5 % without and 6 % with children (+2 % spouse: 6,5 / 8 %); employer 5 %: "Remuneración hasta 2,5 BPC Aporte personal segun situación familiar para remuneraciones hasta 2,5 BPC Situación familiar Aporte básico Aporte adicional Total Sin cónyuge o concubino sin hijos 3 % 0 % 3 % Sin cónyuge o concubino con hijos 3 % 0 % 3 % Con cónyuge o concubino* sin hijos 3 % 2 % 5 % Con cónyuge o concubino* con hijos 3 % 2 % 5 % Remuneración mayor a 2,5 BPC Aporte personal segun situa". Reviewed. -/
theorem anchor_UyTax_fonasaNoChildren : UyTax.fonasaNoChildren = 45 * 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bps_tasas_fonasa_10314.txt (sha256 d8a9b2c4a01ef6f8, offset 6058), in force: Banco de Previsión Social, Tasas Fonasa (bps.gub.uy page 10314, Ley 18.211 arts. 61 and 66): personal 3 % up to 2,5 BPC (+2 % spouse), above 2,5 BPC 4,5 % without and 6 % with children (+2 % spouse: 6,5 / 8 %); employer 5 %: "Remuneración hasta 2,5 BPC Aporte personal segun situación familiar para remuneraciones hasta 2,5 BPC Situación familiar Aporte básico Aporte adicional Total Sin cónyuge o concubino sin hijos 3 % 0 % 3 % Sin cónyuge o concubino con hijos 3 % 0 % 3 % Con cónyuge o concubino* sin hijos 3 % 2 % 5 % Con cónyuge o concubino* con hijos 3 % 2 % 5 % Remuneración mayor a 2,5 BPC Aporte personal segun situa". Reviewed. -/
theorem anchor_UyTax_fonasaLow : UyTax.fonasaLow = 3 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bps_tasas_fonasa_10314.txt (sha256 d8a9b2c4a01ef6f8, offset 6058), in force: Banco de Previsión Social, Tasas Fonasa (bps.gub.uy page 10314, Ley 18.211 arts. 61 and 66): personal 3 % up to 2,5 BPC (+2 % spouse), above 2,5 BPC 4,5 % without and 6 % with children (+2 % spouse: 6,5 / 8 %); employer 5 %: "Remuneración hasta 2,5 BPC Aporte personal segun situación familiar para remuneraciones hasta 2,5 BPC Situación familiar Aporte básico Aporte adicional Total Sin cónyuge o concubino sin hijos 3 % 0 % 3 % Sin cónyuge o concubino con hijos 3 % 0 % 3 % Con cónyuge o concubino* sin hijos 3 % 2 % 5 % Con cónyuge o concubino* con hijos 3 % 2 % 5 % Remuneración mayor a 2,5 BPC Aporte personal segun situa". Reviewed. -/
theorem anchor_UyTax_fonasaSpouse : UyTax.fonasaSpouse = 2 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bps_tasas_fonasa_10314.txt (sha256 d8a9b2c4a01ef6f8, offset 6058), in force: Banco de Previsión Social, Tasas Fonasa (bps.gub.uy page 10314, Ley 18.211 arts. 61 and 66): personal 3 % up to 2,5 BPC (+2 % spouse), above 2,5 BPC 4,5 % without and 6 % with children (+2 % spouse: 6,5 / 8 %); employer 5 % (limit 2,5 BPC in tenths): "Remuneración hasta 2,5 BPC Aporte personal segun situación familiar para remuneraciones hasta 2,5 BPC Situación familiar Aporte básico Aporte adicional Total Sin cónyuge o concubino sin hijos 3 % 0 % 3 % Sin cónyuge o concubino con hijos 3 % 0 % 3 % Con cónyuge o concubino* sin hijos 3 % 2 % 5 % Con cónyuge o concubino* con hijos 3 % 2 % 5 % Remuneración mayor a 2,5 BPC Aporte personal segun situa". Reviewed. -/
theorem anchor_UyTax_fonasaLimitTenthsBPC : UyTax.fonasaLimitTenthsBPC = 25 := by decide
