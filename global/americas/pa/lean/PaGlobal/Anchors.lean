import PaGlobal.Consumption
import PaGlobal.Corporate
import PaGlobal.Social
import PaGlobal.Y2026.Model
import PaGlobal.Y2Wages8

/-!
# PaGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley51_2005_texto_unico_go_2025-05-22.txt (sha256 b3fba4d9a7f3f019, offset 186901), in force: Ley 51 de 2005 (Caja de Seguro Social), texto único as amended by Ley 462 de 2025, Gaceta Oficial 22.5.2025, Invalidez, Vejez y Muerte financing article, num. 2 (a): employer 13.25 % from the entry into force of Ley 462 (18.3.2025) to 28.2.2027: "2. La cuota pagada por los empleadores, la cual será: a. A partir de la entrada en vigencia de la presente Ley y hasta el 28 de febrero de 2027, el equivalente a 13.25 % de los sueldos que paguen a sus empleados.". Reviewed. -/
theorem anchor_PaGlobal_Social_css : PaGlobal.Social.css.sched = TaxKernel.Schedule.flat (1325) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley51_2005_texto_unico_go_2025-05-22.txt (sha256 b3fba4d9a7f3f019, offset 186901), in force: Ley 51 de 2005 (Caja de Seguro Social), texto único as amended by Ley 462 de 2025, Gaceta Oficial 22.5.2025, Invalidez, Vejez y Muerte financing article, num. 2 (a): employer 13.25 % from 18.3.2025: "2. La cuota pagada por los empleadores, la cual será: a. A partir de la entrada en vigencia de la presente Ley y hasta el 28 de febrero de 2027, el equivalente a 13.25 % de los sueldos que paguen a sus empleados.". Reviewed. -/
theorem anchor_PaGlobal_Social_cssNew : PaGlobal.Social.cssNew.sched = TaxKernel.Schedule.flat (1325) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley51_2005_texto_unico_go_2025-05-22.txt (sha256 b3fba4d9a7f3f019, offset 187346), in force: Ley 51 de 2005 (Caja de Seguro Social), texto único as amended by Ley 462 de 2025, Gaceta Oficial 22.5.2025, Invalidez, Vejez y Muerte financing article, num. 3: independent workers 9.36 % of the contributory income: "3. La cuota pagada por los trabajadores independientes, la cual será equivalente al 9.36 % del ingreso cotizable". Reviewed. -/
theorem anchor_PaGlobal_Social_independentQuota : PaGlobal.Social.independentQuota 10000 = 936 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley546_2026_art001.md (sha256 00645779f48ee998, offset 1281), in force: Ley 106 de 1974 art. 4 as amended by Ley 546 de 2026 art. 1 (G.O. 30601-B, 31.8.2026, in force 1.9.2026): excess over 120000 at 0.50/1.00/1.40/1.60/1.80 % by base band to 200000; above 200000 the general 2 % of Ley 106 art. 1 (ley106_1974_art001.md) on the excess: "Base Imponible de la Transferencia Tasa aplicable al excedente de B/.120,000.00 Más de B/.120,000.00 y hasta B/.l30,00O.OO 0.50%". Reviewed.B. -/
theorem anchor_PaGlobal_Y2026_newHousing26_o7b : PaGlobal.Y2026.newHousing26.exempt = 120000 ∧ PaGlobal.Y2026.newHousing26.rate.bands.map (·.rateNum) = [5, 10, 14, 16, 18, 20] ∧ (PaGlobal.Y2026.newHousing26.rate.bands.map (·.upTo)).take 5 = [10000, 30000, 50000, 70000, 80000] ∧ PaGlobal.Y2026.newHousing26.rate.rateDen = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley66_2017_art004.md (sha256 2f8c7e4643e24cf1, offset 341), in force: Código Fiscal art. 766 (main home) as amended by Ley 66 de 2017 art. 4 (0 % / 0.50 % / 0.7 %) and art. 766-A per Ley 66 art. 5 (other property 0 / 0.60 / 0.80 / 1.00 %, limits 30000/250000/500000, file ley66_2017_art005.md); in force 2026. 800000 main home: 0.5 % x 580000 + 0.7 % x 100000 = 3600; 600000 other: 0.6 % x 220000 + 0.8 % x 250000 + 1 % x 100000 = 4320: "2. 0.50 % sobre la base imponible excedente de ciento veinte mil balboas (B/.120 000.00) hasta setecientos mil balboas (B/.700 000.00).". Reviewed.B. -/
theorem anchor_PaGlobal_Y2026_paInmuebles_o7b : PaGlobal.Y2026.paInmuebles 800000 true = 3600 ∧ PaGlobal.Y2026.paInmuebles 600000 false = 4320 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley385_2023_art004.md (sha256 16b9d3b1cd9b50e4, offset 256), in force: Ley 148 de 2020 art. 4 as amended by Ley 385 de 2023 art. 3 (G.O. 29813-C): 270 primaria, 360 premedia, 450 media per year; in force 2026: "1. Doscientos setenta balboas (B/.270.00) para educación primaria". Reviewed.B. -/
theorem anchor_PaGlobal_Y2026_paPaseUChild_o7b : PaGlobal.Y2026.paPaseUChild 8 = 270 ∧ PaGlobal.Y2026.paPaseUChild 13 = 360 ∧ PaGlobal.Y2026.paPaseUChild 16 = 450 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/go26489a_ley8_2010.txt (sha256 ec56da722d7ea410, offset 75944), in force: Código Fiscal art. 1057-V parágrafo 6 as amended by Ley 8 de 2010: 7 % from 1.7.2010; the same parágrafo continues with 10 % (alcohol, lodging) and 15 % (tobacco); in force 2026: "PARÁGRAFO 6. La tarifa de este impuesto será de siete por ciento (7%) a partir del 1 de julio de 2010.". Reviewed.B. -/
theorem anchor_PaGlobal_Consumption_vat_o7b : PaGlobal.Consumption.vat.standard = 700 ∧ PaGlobal.Consumption.vat.reduced = 1000 ∧ PaGlobal.Consumption.vat.reduced2 = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/go26489a_ley8_2010.txt (sha256 ec56da722d7ea410, offset 80687), in force: Código Fiscal art. 1057-V parágrafo 8 (Ley 8 de 2010), in force 2026: small suppliers with annual gross income below B/.36,000 not liable; kernel threshold is inclusive, so 35999 = greatest whole amount below 36000: "cuyo ingreso bruto anual sea inferior a treinta y seis mil balboas (B/.36,000.00)". Reviewed.B. -/
theorem anchor_PaGlobal_Consumption_vat_thr_o7b : PaGlobal.Consumption.vat.threshold = 35999 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/go26489a_ley8_2010.txt (sha256 ec56da722d7ea410, offset 6822), in force: Código Fiscal art. 699 as amended by Ley 8 de 2010 (G.O. 26489-A, 15.3.2010), tarifa general table: 2011 y siguientes 25 % (OCR 'Ysiguíentes'), in force 2026: "2011 Ysiguíentes 25%". Reviewed.B. -/
theorem anchor_PaGlobal_Corporate_regime_o7b : PaGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/go26489a_ley8_2010.txt (sha256 ec56da722d7ea410, offset 37581), in force: Código Fiscal art. 733 as amended by Ley 8 de 2010, in force 2026: dividend 10 % (OCR 'l 0%'): "quedan obligadas a retener el Impuesto de Dividendo o cuota de participación del diez por ciento (l 0%) de las utilidades que distribuyan a sus accionistas o socios cuando estas sean de fuente panameña". Reviewed.B. -/
theorem anchor_PaGlobal_Corporate_wht_div_o7b : (PaGlobal.Corporate.wht.rules.map (·.rateBp)).head? = some 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/go26489a_ley8_2010.txt (sha256 ec56da722d7ea410, offset 16605), in force: Código Fiscal art. 701 lit. h (Ley 8 de 2010 art. 13) for interest and art. 694 parágrafo (same law, 'sobre el cincuenta por ciento (50%) de la suma a ser remitida', offset 2075) for services and royalties: the art. 699 25 % rate on 50 % = 12.5 %, in force 2026: "sobre el cincuenta por ciento (50%) de lo pagado o acreditado al acreedor extranjero". Reviewed.B. -/
theorem anchor_PaGlobal_Corporate_wht_rem_o7b : PaGlobal.Corporate.wht.rules.map (·.rateBp) = [1000, 1250, 1250, 1250] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley51_2005_texto_unico_go_2025-05-22.txt (sha256 b3fba4d9a7f3f019, offset 188239), in force: Ley 51 de 2005 texto único (G.O. 22.5.2025, after Ley 462 de 2025), financing article num. 6, in force 2026. 123457 x 6.75 % = 8333.35 -> 8333: "que será igual a 6.75 % del monto mensual de la pensión". Reviewed.B. -/
theorem anchor_PaGlobal_Social_pensionQuota_o7b : PaGlobal.Social.pensionQuota 123457 = 8333 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley13_1987.txt (sha256 f74422129d7f1183, offset 962), in force: Decreto de Gabinete 168 de 1971 art. Primero num. 3 as replaced by Ley 13 de 1987 art. 1, in force 2026. 123457 x 2.75 % = 3395.07 -> 3395: "3. Del 2.75% de los ingresos anuales, sujetos al impuesto sobre la renta, declarados por los trabajadores independientes". Reviewed.B. -/
theorem anchor_PaGlobal_Social_independentEducationQuota_o7b : PaGlobal.Social.independentEducationQuota 123457 = 3395 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley13_1987.txt (sha256 f74422129d7f1183, offset 429), in force: Decreto de Gabinete 168 de 1971 art. Primero num. 1 as replaced by Ley 13 de 1987 art. 1, in force 2026: employer 1.50 % = 3/200: "1. Del 1.50% de los salarios básicos pagados que, será aportado por los patronos.". Reviewed.B. -/
theorem anchor_PaGlobal_Y2Wages8_levies26_o7b : (PaGlobal.Y2Wages8.levies26.map fun l => l.rules.map fun r => (r.rateNum, r.rateDen)) = [[(3, 200)]] := by decide
