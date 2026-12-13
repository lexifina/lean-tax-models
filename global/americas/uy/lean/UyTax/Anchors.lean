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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uy_dgi_bfc2026_gubuy_20261127.txt (sha256 de3581224a93e79c, offset 1436), in force: DGI, Base ficta de contribución (BFC) 2026 (gub.uy, guía of 10.9.2026, fetched 27.11.2026; copied by A25 from exchange/law/UY + ARCHIVE_INDEX): BFC from January 2026 $ 1.847,96, from January 2025 $ 1.744,40 (cents): "Vigencia Valor $ Enero/2026 1.847,96 Enero/2025 1.744,40". Reviewed. -/
theorem anchor_UyTax_bfcCents_a25 : UyTax.bfcCents 2026 = 184796 ∧ UyTax.bfcCents 2025 = 174440 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uy_impo_dec317-2025_20261128.txt (sha256 a0673ad990d3787f, offset 13548), in force: Decreto 317/025 art. 18 (IMPO, fetched 28.11.2026; copied by A25 from exchange/law/UY + ARCHIVE_INDEX): CPE (cuota promedio equivalente, Ley 18.211 art. 55 inc. 3) $ 6.693 from 1 January 2026 (the first component; the July 2026 value 6 858 is in a later decree not in the exchange and is not anchored): "se establece en $ 6.693 (pesos uruguayos seis mil seiscientos noventa y tres". Reviewed. -/
theorem anchor_UyTax_serviceHealthMonthlyCpe_jan2026_a25 : (UyTax.serviceHealthMonthlyCpe 2026).1 = 6693 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bps_valores_hist_id12_tope_c.html (sha256 de0e2caf51c7a0b1, offset 3025), in force: BPS Valores históricos, Tope de aportación jubilatoria (Ley 16.713 arts. 7 C and 181), held bps_valores_hist_id12_tope_c.html: $ 288.836 from February 2026, $ 272.564 from February 2025 (applies January 2026). Conditions: monthly cap on employee pension base: modelled; January/February split: modelled.: "<td align="left">Febrero/2026</td><td class="celda-numero">$ 288.836,00</td></tr><tr><td align="left">Febrero/2025</td><td class="celda-numero">$ 272.564,00</td>". Reviewed. -/
-- provenance: statute (BPS tope 'Febrero/2026 $ 288.836,00')
theorem anchor_UyTax_montepioMonthlyCap26_o6 : UyTax.montepioMonthlyCap26 = 288836 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bps_valores_hist_id12_tope_c.html (sha256 de0e2caf51c7a0b1, offset 3025), in force: BPS Valores históricos, Tope de aportación jubilatoria (Ley 16.713 arts. 7 C and 181), held bps_valores_hist_id12_tope_c.html: $ 288.836 from February 2026, $ 272.564 from February 2025 (applies January 2026). Conditions: monthly cap on employee pension base: modelled; January/February split: modelled.: "<td align="left">Febrero/2026</td><td class="celda-numero">$ 288.836,00</td></tr><tr><td align="left">Febrero/2025</td><td class="celda-numero">$ 272.564,00</td>". Reviewed. -/
-- provenance: statute (January at Febrero/2025 cap $ 272.564 + 11 months at Febrero/2026 cap $ 288.836: 272 564 + 11 x 288 836 = 272 564 + 3 177 196 = 3 449 760)
theorem anchor_UyTax_montepioAnnualCap26_o6 : UyTax.montepioAnnualCap26 = 3449760 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/todgi_t7_2024.txt (sha256 6cc8b1b1ef27d54b, offset 99750), in force: T.O. 2023 Título 7 (IMPO integrated text, incl. Ley 20.446) art. 48 A) scale for individuals, in force 2025 and 2026. Conditions: annual BPC-band scale: modelled; family-unit scales B/C: not used by this definition.: "Hasta el Mínimo No Imponible General (MNIG) de 84 Bases de Prestaciones y Contribuciones (BPC) Exento Más del MNIG y hasta 120 BPC 10% Más de 120 BPC y hasta 180 BPC 15% Más de 180 BPC y hasta 360 BPC 24% Más de 360 BPC y hasta 600 BPC 25% Más de 600 BPC y hasta 900 BPC 27% Más de 900 BPC y hasta 1.380 BPC 31% Más de 1.380 BPC 36%". Reviewed. -/
-- provenance: statute (Título 7 scale: 84 BPC exento; 120 10%; 180 15%; 360 24%; 600 25%; 900 27%; 1.380 31%; above 36%, rates x100 bp)
theorem anchor_UyTax_art37AUnits_o6 : UyTax.art37AUnits = [(0, 0), (84, 1000), (120, 1500), (180, 2400), (360, 2500), (600, 2700), (900, 3100), (1380, 3600)] := by decide
