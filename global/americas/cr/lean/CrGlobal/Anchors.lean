import CrGlobal.Consumption
import CrGlobal.Corporate
import CrGlobal.RealProperty
import CrGlobal.Social
import CrGlobal.Y2026.Pit.Params
import CrGlobal.Y2026.Property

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
/-- law/cr_de44867_art3_gl_20261212.md (sha256 8cd8576b278f03c5, offset 270), in force: Decreto 44867-H art. 3, version 1 in force 2026-01-01 (período 2026): taxis, buses, heavy goods ₡9.200: "a la suma de nueve mil doscientos colones (₵ 9.200)". Reviewed. -/
theorem anchor_CrGlobal_Y2026_Property_crBus26_o8 : CrGlobal.Y2026.Property.crBus26.fixed = 9200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cr_de44867_art3_gl_20261212.md (sha256 8cd8576b278f03c5, offset 270), in force: Decreto 44867-H art. 3, in force 2026-01-01: ₡9.200 (electric age factors from Ley 9518 not anchored here): "a la suma de nueve mil doscientos colones (₵ 9.200)". Reviewed. -/
theorem anchor_CrGlobal_Y2026_Property_crBusEv26_o8 : CrGlobal.Y2026.Property.crBusEv26.fixed = 9200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cr_de44867_art3_gl_20261212.md (sha256 8cd8576b278f03c5, offset 270), in force: Decreto 44867-H art. 3, in force 2026-01-01: vehículos de carga pesada ₡9.200: "a la suma de nueve mil doscientos colones (₵ 9.200)". Reviewed. -/
theorem anchor_CrGlobal_Y2026_Property_crHeavyTruck26_o8 : CrGlobal.Y2026.Property.crHeavyTruck26.fixed = 9200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cr_de44867_art3_gl_20261212.md (sha256 8cd8576b278f03c5, offset 270), in force: Decreto 44867-H art. 3, in force 2026-01-01: ₡9.200: "a la suma de nueve mil doscientos colones (₵ 9.200)". Reviewed. -/
theorem anchor_CrGlobal_Y2026_Property_crHeavyTruckEv26_o8 : CrGlobal.Y2026.Property.crHeavyTruckEv26.fixed = 9200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iva_ley6826_sinalevi_v150649.txt (sha256 3d2c4922b78e3b2b, offset 28443), in force: Ley 6826 (Ley del IVA) art. 10, SINALEVI version 150649 (current): "Artículo 10- Tarifa del impuesto. La tarifa del impuesto es del trece por ciento (13%) para todas las operaciones sujetas al pago del impuesto". Reviewed. -/
theorem anchor_CrGlobal_Consumption_vat_standard : CrGlobal.Consumption.vat.standard = 1300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley7509_ibi_sinalevi_v148757.txt (sha256 cae37274edd00ba6, offset 27050), in force: Ley 7509 art. 23, SINALEVI version 148757 (current): "En todo el país, el porcentaje del impuesto será de un cuarto por ciento (0,25%) y se aplicará sobre el valor del inmueble registrado por la Administración Tributaria.". Reviewed. -/
theorem anchor_CrGlobal_RealProperty_ibi : CrGlobal.RealProperty.ibi.rate.bands.map (·.rateNum) = [25] ∧ CrGlobal.RealProperty.ibi.rate.rateDen = 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cr_ley4351_art5_gl_20261212.md (sha256 d8aab490c9056ae3, offset 83), in force: Ley 4351 art. 5 a), Global law costa-rica-law current version (last change Ley 10234, 2022-05-23): employer 0.5 %: "a) Un aporte del ½ % mensual sobre las remuneraciones, sean salarios o sueldos que deben pagar los patronos". Reviewed. -/
theorem anchor_CrGlobal_Social_bp_o8 : CrGlobal.Social.bp.sched = TaxKernel.Schedule.flat 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cr_ley7983_art3_gl_20261212.md (sha256 5805a299a57a9bd8, offset 100), in force: Ley 7983 art. 3 (reformed by Ley 9906 of 2020), current version (last change Ley 10707, 2025-05-20): 1.5 %: "Todo patrono, público o privado, aportará a un fondo de capitalización laboral un uno y medio por ciento (1.5%) calculado sobre el salario mensual del trabajador.". Reviewed. -/
theorem anchor_CrGlobal_Social_fcl_o8 : CrGlobal.Social.fcl.sched = TaxKernel.Schedule.flat 150 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cr_ley7983_art13_gl_20261212.md (sha256 21e712d58a9d1e12, offset 639), in force: Ley 7983 art. 13 c) (Ley 9906 of 2020), current version: employer 3 %: "c) Un aporte de los patronos del tres por ciento (3%) mensual sobre los sueldos, los salarios y las remuneraciones de los trabajadores.". Reviewed. -/
theorem anchor_CrGlobal_Social_rop_o8 : CrGlobal.Social.rop.sched = TaxKernel.Schedule.flat 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cr_ley5662_art15_gl_20261212.md (sha256 bdb6278eb6cc95b0, offset 500), in force: Ley 5662 art. 15 b), current version 30 of 30 (Ley 10875, in force 2026-04-10): 5 %: "b) Los patronos públicos y privados deberán pagar al Fondo un cinco por ciento (5%) sobre el total de sueldos y salarios que paguen mensualmente a sus trabajadores.". Reviewed. -/
theorem anchor_CrGlobal_Social_fodesaf_o8 : CrGlobal.Social.fodesaf.sched = TaxKernel.Schedule.flat 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cr_ley4760_art14_gl_20261212.md (sha256 79f7d60faab4ce63, offset 148), in force: Ley 4760 art. 14 a), current version 7 of 7 (Ley 10555, 2024-11-20): 0.5 %: "a) Un aporte de los patronos de la empresa privada en general, correspondiente al medio por ciento mensual sobre las remuneraciones". Reviewed. -/
theorem anchor_CrGlobal_Social_imas_o8 : CrGlobal.Social.imas.sched = TaxKernel.Schedule.flat 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cr_ley6868_art15_gl_20261212.md (sha256 b6856d53b20a3dc4, offset 89), in force: Ley 6868 art. 15 a) (Ley 7983 art. 89), current version 13 of 13 (2023-12-06): 1.5 % (5+ permanent workers; agricultural 0.5 % not modelled): "a) El uno coma cinco por ciento (1,5%) sobre el monto total de las planillas de salarios pagadas mensualmente por los patronos particulares de todos los sectores económicos cuando ocupen en forma permanente por lo menos a cinco trabajadores.". Reviewed. -/
theorem anchor_CrGlobal_Social_ina_o8 : CrGlobal.Social.ina.sched = TaxKernel.Schedule.flat 150 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cr_ley7092_art31ter_gl_20261212.md (sha256 666d046055196e36, offset 0), in force: Global law costa-rica-law (SINALEVI consolidated, ficha 10969): Ley 7092 (Ley del Impuesto sobre la Renta) art. 31 ter: capital income and gains 15 %: "Artículo 31 ter- Tarifa del impuesto. La tarifa aplicable a la renta imponible de las rentas de capital y a la de las ganancias de capital será del quince por ciento (15%).". Reviewed. -/
theorem anchor_CrTax26_capitalRate_a21 : CrTax26.capitalRate = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cr_ley7092_art29_gl_20261212.md (sha256 917d1cbf2ec5733a, offset 239), in force: Global law costa-rica-law (SINALEVI consolidated, ficha 10969): Ley 7092 (Ley del Impuesto sobre la Renta) art. 29.3: 15 % flat reduction of gross real-estate income: "3. Para la deducción de gastos, el contribuyente podrá aplicar una reducción del quince por ciento (15%) del ingreso bruto". Reviewed. -/
theorem anchor_CrTax26_rentLumpRate_a21 : CrTax26.rentLumpRate = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cr_ley7092_art59_gl_20261212.md (sha256 31b5bb678c10514e, offset 312), in force: Global law costa-rica-law (SINALEVI consolidated, ficha 10969): Ley 7092 (Ley del Impuesto sobre la Renta) art. 59: b) wages and pensions 10 %, c) fees 25 %, g) dividends 15 %, h) interest and capital-goods rents 15 %, j) technical advice and royalties 25 % (the 5 % dividend case of g) is not modelled): "b) Por las pensiones, las jubilaciones, los salarios y cualquier otra remuneración que se pague por trabajo personal ejecutado en relación de dependencia, se pagará una tarifa del diez por ciento (10%). c) Por los honorarios, las comisiones, las dietas y otras prestaciones de servicios personales ejecutados sin que medie relación de dependencia, se pagará una tarifa del veinticinco por ciento (25%". Reviewed. -/
theorem anchor_CrGlobal_Corporate_wht_a21 : CrGlobal.Corporate.wht.rules.map (·.rateBp) = [15 * 100, 25 * 100, 25 * 100, 15 * 100, 10 * 100, 10 * 100, 15 * 100, 25 * 100] := by decide
