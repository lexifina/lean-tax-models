import CrGlobal.Consumption
import CrGlobal.RealProperty
import CrGlobal.Y2026.Pit.Params

/-!
# CrGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dec45333_2025_sinalevi_v148657_20261211.txt (sha256 0d773773801bbb1d, offset 6260), in force: Decreto Ejecutivo 45333-H (10.11.2025, SINALEVI idFichaNorma 105834 v148657, vigente), tramos y créditos from 1.1.2026; art. 1 a) (Ley 7092 art. 33): "a) Las rentas de hasta ¢918.000,00 (novecientos dieciocho mil colones) mensuales no estarán sujetas al impuesto. b) Sobre el exceso de ¢918.000,00 (novecientos dieciocho mil colones) mensuales y hasta ¢1.347.000,00 (un millón trescientos cuarenta y siete mil colones) mensuales, se pagará el diez por ciento (10%). c) Sobre el exceso de ¢1.347.000,00 (un millón trescientos cuarenta y siete mil colon" -- text 918000 x 1 = 918000. Reviewed. -/
theorem anchor_CrTax26_salaryExemptMonth : CrTax26.salaryExemptMonth = 918000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dec45333_2025_sinalevi_v148657_20261211.txt (sha256 0d773773801bbb1d, offset 6260), in force: Decreto Ejecutivo 45333-H (10.11.2025, SINALEVI idFichaNorma 105834 v148657, vigente), tramos y créditos from 1.1.2026; art. 1 a)-e): "a) Las rentas de hasta ¢918.000,00 (novecientos dieciocho mil colones) mensuales no estarán sujetas al impuesto. b) Sobre el exceso de ¢918.000,00 (novecientos dieciocho mil colones) mensuales y hasta ¢1.347.000,00 (un millón trescientos cuarenta y siete mil colones) mensuales, se pagará el diez por ciento (10%). c) Sobre el exceso de ¢1.347.000,00 (un millón trescientos cuarenta y siete mil colon". Reviewed. -/
theorem anchor_CrTax26_salaryScale : CrTax26.salaryScale = TaxKernel.Schedule.ofList [(0, 0), (918000, 1000), (1347000, 1500), (2364000, 2000), (4727000, 2500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dec45333_2025_sinalevi_v148657_20261211.txt (sha256 0d773773801bbb1d, offset 7506), in force: Decreto Ejecutivo 45333-H (10.11.2025, SINALEVI idFichaNorma 105834 v148657, vigente), tramos y créditos from 1.1.2026; art. 2 i (Ley 7092 art. 34): "i. Por cada hijo, la suma de mil setecientos diez colones (¢1.710,00) ii. Por el cónyuge, la suma de dos mil quinientos noventa colones (¢2.590,00)" -- text 1710 x 1 = 1710. Reviewed. -/
theorem anchor_CrTax26_creditChildMonth : CrTax26.creditChildMonth = 1710 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dec45333_2025_sinalevi_v148657_20261211.txt (sha256 0d773773801bbb1d, offset 7506), in force: Decreto Ejecutivo 45333-H (10.11.2025, SINALEVI idFichaNorma 105834 v148657, vigente), tramos y créditos from 1.1.2026; art. 2 ii: "i. Por cada hijo, la suma de mil setecientos diez colones (¢1.710,00) ii. Por el cónyuge, la suma de dos mil quinientos noventa colones (¢2.590,00)" -- text 2590 x 1 = 2590. Reviewed. -/
theorem anchor_CrTax26_creditSpouseMonth : CrTax26.creditSpouseMonth = 2590 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dec45333_2025_sinalevi_v148657_20261211.txt (sha256 0d773773801bbb1d, offset 9485), in force: Decreto Ejecutivo 45333-H (10.11.2025, SINALEVI idFichaNorma 105834 v148657, vigente), tramos y créditos from 1.1.2026; art. 4 i) (Ley 7092 art. 15 c), Ley 10667): "i) Las rentas de hasta ¢6.244.000,00 (seis millones doscientos cuarenta y cuatro mil colones) anuales, no estarán sujetas al impuesto. ii) Sobre el exceso de ¢6.244.000,00 (seis millones doscientos cuarenta y cuatro mil colones) anuales y hasta ¢8.329. 000,00 (ocho millones trescientos veintinueve mil colones) anuales, se pagará el diez por ciento (10%). iii) Sobre el exceso de ¢8.329.000,00 (ocho" -- text 6244000 x 1 = 6244000. Reviewed. -/
theorem anchor_CrTax26_profitExemptYear : CrTax26.profitExemptYear = 6244000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dec45333_2025_sinalevi_v148657_20261211.txt (sha256 0d773773801bbb1d, offset 9485), in force: Decreto Ejecutivo 45333-H (10.11.2025, SINALEVI idFichaNorma 105834 v148657, vigente), tramos y créditos from 1.1.2026; art. 4 i)-v): "i) Las rentas de hasta ¢6.244.000,00 (seis millones doscientos cuarenta y cuatro mil colones) anuales, no estarán sujetas al impuesto. ii) Sobre el exceso de ¢6.244.000,00 (seis millones doscientos cuarenta y cuatro mil colones) anuales y hasta ¢8.329. 000,00 (ocho millones trescientos veintinueve mil colones) anuales, se pagará el diez por ciento (10%). iii) Sobre el exceso de ¢8.329.000,00 (ocho". Reviewed. -/
theorem anchor_CrTax26_profitScale : CrTax26.profitScale = TaxKernel.Schedule.ofList [(0, 0), (6244000, 1000), (8329000, 1500), (10414000, 2000), (20872000, 2500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dec45333_2025_sinalevi_v148657_20261211.txt (sha256 0d773773801bbb1d, offset 10787), in force: Decreto Ejecutivo 45333-H (10.11.2025, SINALEVI idFichaNorma 105834 v148657, vigente), tramos y créditos from 1.1.2026; art. 5 a): "a) Por cada hijo el crédito fiscal será de veinte mil quinientos veinte colones (¢20.520,00) anuales, que es el resultado de multiplicar por doce (12) el monto mensual contemplado en el inciso i) del artículo 34 de esta Ley. b) Por el cónyuge el crédito fiscal será de treinta y un mil ochenta colones (¢31.080,00) anuales" -- text 20520 x 1 = 20520. Reviewed. -/
theorem anchor_CrTax26_creditChildYear : CrTax26.creditChildYear = 20520 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dec45333_2025_sinalevi_v148657_20261211.txt (sha256 0d773773801bbb1d, offset 10787), in force: Decreto Ejecutivo 45333-H (10.11.2025, SINALEVI idFichaNorma 105834 v148657, vigente), tramos y créditos from 1.1.2026; art. 5 b): "a) Por cada hijo el crédito fiscal será de veinte mil quinientos veinte colones (¢20.520,00) anuales, que es el resultado de multiplicar por doce (12) el monto mensual contemplado en el inciso i) del artículo 34 de esta Ley. b) Por el cónyuge el crédito fiscal será de treinta y un mil ochenta colones (¢31.080,00) anuales" -- text 31080 x 1 = 31080. Reviewed. -/
theorem anchor_CrTax26_creditSpouseYear : CrTax26.creditSpouseYear = 31080 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dec45333_2025_sinalevi_v148657_20261211.txt (sha256 0d773773801bbb1d, offset 9485), in force: Decreto Ejecutivo 45333-H (10.11.2025, SINALEVI idFichaNorma 105834 v148657, vigente), tramos y créditos from 1.1.2026; art. 4 with Ley 7092 art. 15 c) ii (Ley 8114 art. 21 b)): the exempt band less the Title II exempt amount used: "i) Las rentas de hasta ¢6.244.000,00 (seis millones doscientos cuarenta y cuatro mil colones) anuales, no estarán sujetas al impuesto. ii) Sobre el exceso de ¢6.244.000,00 (seis millones doscientos cuarenta y cuatro mil colones) anuales y hasta ¢8.329. 000,00 (ocho millones trescientos veintinueve mil colones) anuales, se pagará el diez por ciento (10%). iii) Sobre el exceso de ¢8.329.000,00 (ocho". Reviewed. -/
theorem anchor_CrTax26_profitScaleFor : CrTax26.profitScaleFor 0 = CrTax26.profitScale ∧ CrTax26.profitScaleFor 11016000 = TaxKernel.Schedule.ofList [(0, 1000), (8329000, 1500), (10414000, 2000), (20872000, 2500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iva_ley6826_sinalevi_v150649.txt (sha256 3d2c4922b78e3b2b, offset 28443), in force: Ley 6826 (Ley del IVA) art. 10, SINALEVI version 150649 (current): "Artículo 10- Tarifa del impuesto. La tarifa del impuesto es del trece por ciento (13%) para todas las operaciones sujetas al pago del impuesto". Reviewed. -/
theorem anchor_CrGlobal_Consumption_vat_standard : CrGlobal.Consumption.vat.standard = 1300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley7509_ibi_sinalevi_v148757.txt (sha256 cae37274edd00ba6, offset 27050), in force: Ley 7509 art. 23, SINALEVI version 148757 (current): "En todo el país, el porcentaje del impuesto será de un cuarto por ciento (0,25%) y se aplicará sobre el valor del inmueble registrado por la Administración Tributaria.". Reviewed. -/
theorem anchor_CrGlobal_RealProperty_ibi : CrGlobal.RealProperty.ibi.rate.bands.map (·.rateNum) = [25] ∧ CrGlobal.RealProperty.ibi.rate.rateDen = 10000 := by decide
