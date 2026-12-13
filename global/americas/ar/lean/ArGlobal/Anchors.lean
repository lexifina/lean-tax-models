import ArGlobal.Consumption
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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iva_23349_texact.txt (sha256 07592d04b64649f9, offset 114713), in force: Ley de IVA (t.o. 1997, Ley 23.349) art. 28 first para., InfoLEG texto actualizado (id in law/iva_23349_texact.htm); the Decreto 2312/2002 19 % note covered 18.11.2002-17.1.2003 only; in force 2026; 21 % = 2100 bp; reduced = "cincuenta por ciento (50%) de la establecida en el primer párrafo" = 10,5 % = 1050 bp: "La alícuota del impuesto será del veintiuno por ciento (21%).". Reviewed. -/
theorem anchor_ArGlobal_Consumption_vat_o8 : ArGlobal.Consumption.vat.standard = 2100 ∧ ArGlobal.Consumption.vat.reduced = 1050 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley24674_texact.txt (sha256 ccabf60e94f444b7, offset 24414), in force: Ley 24.674 (impuestos internos), InfoLEG texto actualizado id 38621: art.15 cigarrillos 73 % (Ley 27.742 art. 230); art.16 "tasa del veinte por ciento (20%)"; art.18 "veinticinco por ciento (25%)"; art.25 cervezas "catorce por ciento (14%)", exempt "hasta uno coma dos grados de alcohol en volumen (1,2° GL)"; art.23 c) "(i) 1a clase ... veinte por ciento (20%) (ii) 2a clase ... veintiséis por ciento (26%)"; art.26 "OCHO POR CIENTO (8%)"; in force 2026: "un gravamen del setenta y tres por ciento (73%)". Reviewed. -/
theorem anchor_ArGlobal_Consumption_internos_o8 : (ArGlobal.Consumption.internos.map (·.adValoremBp)) = [7300, 2000, 2500, 0, 1400, 2000, 2600, 800] := by decide
