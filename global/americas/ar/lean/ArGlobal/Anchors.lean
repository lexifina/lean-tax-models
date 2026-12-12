import ArGlobal.Social
import ArGlobal.Y2026.Corporate
import ArGlobal.Y2026.Pit.Basic

/-!
# ArGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lig_actualizado.txt (sha256 826e280584f1b6ad, offset 67704), in force: Ley de Impuesto a las Ganancias (t.o. 2019) texto actualizado (InfoLEG), arts. as substituted by Ley 27.743 (B.O. 08/07/2024), base amounts before the annual IPC adjustment; art. 30 a): "a) En concepto de ganancias no imponibles, la suma de pesos tres millones noventa y un mil treinta y cinco ($ 3.091.035)" -- text 3091035 x 1 = 3091035. Reviewed. -/
theorem anchor_ArTax26_baseMNI : ArTax26.baseMNI = 3091035 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lig_actualizado.txt (sha256 826e280584f1b6ad, offset 184495), in force: Ley de Impuesto a las Ganancias (t.o. 2019) texto actualizado (InfoLEG), arts. as substituted by Ley 27.743 (B.O. 08/07/2024), base amounts before the annual IPC adjustment; art. 94 first paragraph (table cells run together in the InfoLEG text: limits 1.200.000 ... 36.450.000): "0.000,003.600.000,00168.000,00122.400.000,003.600.000,005.400.000,00312.000,00153.600.000,005.400.000,0010.800.000,00582.000,00195.400.000,0010.800.000,0016.200.000,001.608.000,002310.800.000,0016.200.000,0024.300.000,002.850.000,002716.200.000,0024.300.000,0036.450.000,005.037.000,003124.300.000,0036.450.000,00en adelante8.803.500,003536.450.000,00". Reviewed. -/
theorem anchor_ArTax26_baseLimits : ArTax26.baseLimits = [0, 1200000, 2400000, 3600000, 5400000, 10800000, 16200000, 24300000, 36450000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lig_actualizado.txt (sha256 826e280584f1b6ad, offset 184495), in force: Ley de Impuesto a las Ganancias (t.o. 2019) texto actualizado (InfoLEG), arts. as substituted by Ley 27.743 (B.O. 08/07/2024), base amounts before the annual IPC adjustment; art. 94 first paragraph (rates 5, 9, 12, 15, 19, 23, 27, 31, 35 %): "0.000,003.600.000,00168.000,00122.400.000,003.600.000,005.400.000,00312.000,00153.600.000,005.400.000,0010.800.000,00582.000,00195.400.000,0010.800.000,0016.200.000,001.608.000,002310.800.000,0016.200.000,0024.300.000,002.850.000,002716.200.000,0024.300.000,0036.450.000,005.037.000,003124.300.000,0036.450.000,00en adelante8.803.500,003536.450.000,00". Reviewed. -/
theorem anchor_ArTax26_rates : ArTax26.rates = [500, 900, 1200, 1500, 1900, 2300, 2700, 3100, 3500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lig_actualizado.txt (sha256 826e280584f1b6ad, offset 195657), in force: LIG (t.o. 2019) art. 97 as amended by Ley 27.630 art. 7 (InfoLEG texto actualizado); dividend rule only: "derivada de los dividendos y utilidades a que se refieren los artículos 49 y 50, tributará a la alícuota del siete por ciento (7%)". Reviewed. -/
theorem anchor_ArGlobal_Y2026_Corporate_wht_dividend : (ArGlobal.Y2026.Corporate.wht.rules.head?.map (·.rateBp)) = some 700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley23660_texact.txt (sha256 a439243e40d2e05c, offset 16090), in force: Ley 23.660 art. 16 a) (5 % as substituted by Ley 25.239) with Ley 25.565 art. 80 restoring 6 % (InfoLEG texto actualizado); the model docstring quotes the wording that Ley 27.802 art. 165 puts in force from 1 Jan 2027, same 6 %: "por art. 80 de la Ley N° 25.565 B.O. 21/3/2002, se restituye al (6 %) la alícuota en concepto de contribución patronal al Sistema de Obras Sociales". Reviewed. -/
theorem anchor_ArGlobal_Social_obraSocial : ArGlobal.Social.obraSocial.sched = TaxKernel.Schedule.flat 600 := by decide
