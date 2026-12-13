import GtTax.Basic

/-!
# GtTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sat_decreto_10-2012_lat_wb20260417.txt (sha256 b8a4d6d1bf008d39, offset 129268), in force: Decreto 10-2012 Ley de Actualización Tributaria, SAT consolidated PDF (portal.sat.gob.gt, an archived copy 17.4.2026, in force 2026): art. 73: "ARTICULO 73. Tipos impositivos y determinación del impuesto. Los tipos impositivos aplicables a la renta imponible calculada conforme el artículo anterior, son del cinco y siete por ciento (5% y 7%), según el rango de renta imponible, y se aplican de acuerdo con la siguiente escala: Rango de renta imponible Importe fijo Tipo impositivo de Q.0.01 a Q 300,000.00 Q.0.00 5% sobre la renta imponible. 7". Reviewed. -/
theorem anchor_GtTax_art73Bands : GtTax.art73Bands = TaxKernel.Schedule.ofList [(0, 5 * 100), (300000, 7 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sat_decreto_10-2012_lat_wb20260417.txt (sha256 b8a4d6d1bf008d39, offset 129268), in force: Decreto 10-2012 Ley de Actualización Tributaria, SAT consolidated PDF (portal.sat.gob.gt, an archived copy 17.4.2026, in force 2026): art. 73 (fixed Q.15,000.00 at Q.300,000): "ARTICULO 73. Tipos impositivos y determinación del impuesto. Los tipos impositivos aplicables a la renta imponible calculada conforme el artículo anterior, son del cinco y siete por ciento (5% y 7%), según el rango de renta imponible, y se aplican de acuerdo con la siguiente escala: Rango de renta imponible Importe fijo Tipo impositivo de Q.0.01 a Q 300,000.00 Q.0.00 5% sobre la renta imponible. 7". Reviewed. -/
theorem anchor_GtTax_art73 : GtTax.art73.map (fun r => (r.lo, r.base, r.rate)) = [(0, 0, 5 * 100), (300000, 15000, 7 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sat_decreto_10-2012_lat_wb20260417.txt (sha256 b8a4d6d1bf008d39, offset 88641), in force: Decreto 10-2012 Ley de Actualización Tributaria, SAT consolidated PDF (portal.sat.gob.gt, an archived copy 17.4.2026, in force 2026): art. 44 monthly scale x 12 (art. 45: monthly periods): "ARTICULO 44. Tipos impositivos y determinación del impuesto. Los tipos impositivos de este régimen aplicables a la renta imponible calculada conforme el artículo anterior, serán los siguientes: Rango de renta Importe fijo Tipo impositivo de imponible mensual Q.0.01 a Q.30,000.00 Q.0.00 5% sobre la renta imponible Q.30,000.01 en adelante Q.1,500.00 7% sobre el excedente de Q.30,000.00". Reviewed. -/
theorem anchor_GtTax_art44Annual : GtTax.art44Annual.map (fun r => (r.lo, r.base, r.rate)) = [(0, 0, 5 * 100), (12 * 30000, 12 * 1500, 7 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sat_decreto_10-2012_lat_wb20260417.txt (sha256 b8a4d6d1bf008d39, offset 81544), in force: Decreto 10-2012 Ley de Actualización Tributaria, SAT consolidated PDF (portal.sat.gob.gt, an archived copy 17.4.2026, in force 2026): art. 36: "ARTICULO 36. Tipo impositivo en el Régimen Sobre las Utilidades de Actividades Lucrativas. Los contribuyentes inscritos a este régimen aplican a la base imponible determinada el tipo impositivo del veinticinco por ciento (25%).". Reviewed. -/
theorem anchor_GtTax_utilidadesRate : GtTax.utilidadesRate = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sat_decreto_10-2012_lat_wb20260417.txt (sha256 b8a4d6d1bf008d39, offset 127285), in force: Decreto 10-2012 Ley de Actualización Tributaria, SAT consolidated PDF (portal.sat.gob.gt, an archived copy 17.4.2026, in force 2026): art. 72 a.: "a. Hasta sesenta mil Quetzales (Q.60,000.00), de los cuales cuarenta y ocho mil Quetzales (Q.48,000.00) corresponden a gastos personales". Reviewed. -/
theorem anchor_GtTax_personalExpenses : GtTax.personalExpenses = 48000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sat_decreto_10-2012_lat_wb20260417.txt (sha256 b8a4d6d1bf008d39, offset 127285), in force: Decreto 10-2012 Ley de Actualización Tributaria, SAT consolidated PDF (portal.sat.gob.gt, an archived copy 17.4.2026, in force 2026): art. 72 a.: "a. Hasta sesenta mil Quetzales (Q.60,000.00), de los cuales cuarenta y ocho mil Quetzales (Q.48,000.00) corresponden a gastos personales sin necesidad de comprobación alguna; y, doce mil Quetzales (Q.12,000.00) que podrá acreditar por el Impuesto al Valor Agregado". Reviewed. -/
theorem anchor_GtTax_vatCreditCap : GtTax.vatCreditCap = 12000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sat_decreto_10-2012_lat_wb20260417.txt (sha256 b8a4d6d1bf008d39, offset 146211), in force: Decreto 10-2012 Ley de Actualización Tributaria, SAT consolidated PDF (portal.sat.gob.gt, an archived copy 17.4.2026, in force 2026): art. 88 num. 2: "2. La base imponible de las rentas de capital inmobiliario, la constituye la renta generada en dinero o en especie representada por el importe total pagado, acreditado o de cualquier forma puesto a disposición del contribuyente, menos un treinta por ciento (30%) de esa renta en concepto de gastos". Reviewed. -/
theorem anchor_GtTax_rentExpenseBp : GtTax.rentExpenseBp = 30 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sat_decreto_10-2012_lat_wb20260417.txt (sha256 b8a4d6d1bf008d39, offset 151176), in force: Decreto 10-2012 Ley de Actualización Tributaria, SAT consolidated PDF (portal.sat.gob.gt, an archived copy 17.4.2026, in force 2026): art. 93: "ARTICULO 93. Tipo impositivo para la distribución de dividendos, ganancias y utilidades. El tipo impositivo para la distribución de dividendos, ganancias y utilidades, independientemente de la denominación o contabilización que se le dé, es del cinco por ciento (5%).". Reviewed. -/
theorem anchor_GtTax_dividendRate : GtTax.dividendRate = 5 * 100 := by decide
