import EsGlobal.Consumption
import EsGlobal.Corporate
import EsGlobal.Cover
import EsGlobal.CxxConcepts
import EsGlobal.Other
import EsGlobal.Social
import EsGlobal.Wealth
import EsGlobal.Y2026.Corporate
import EsGlobal.Y2026.Hogar
import EsGlobal.Y2026.Pit.Household
import EsGlobal.Y2026.Pit.Params
import EsGlobal.Y2026.Pit.Withholding
import EsGlobal.Y2026.Pit.Work
import EsGlobal.Y2026.PitLine
import EsGlobal.Y2026.Req51ErdIntangible
import EsGlobal.Y2026.Social

/-!
# EsGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/liva_boe_20261211.txt (sha256 cddf88aa7b5d6725, offset 368315), in force: Ley 37/1992 (LIVA) art. 90 Uno, BOE texto consolidado (read 2026-12-11); art. 91 Uno 10 %, Dos 4 % (same file): "Uno. El impuesto se exigirá al tipo del 21 por ciento, salvo lo dispuesto en el artículo siguiente.". Reviewed. -/
theorem anchor_EsGlobal_Consumption_vat : EsGlobal.Consumption.vat.standard = 2100 ∧ EsGlobal.Consumption.vat.reduced = 1000 ∧ EsGlobal.Consumption.vat.superReduced = 400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 281773), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 63.1 1.º (table: no text_values, cells adjacent): "0,00 0,00 12.450,00 9,50 12.450,00 1.182,75 7.750,00 12,00 20.200,00 2.112,75 15.000,00 15,00 35.200,00 4.362,75 24.800,00 18,50 60.000,00 8.950,75 240.000,00 22,50 300.000,00 62.950,75 En adelante 24,50". Reviewed. -/
theorem anchor_ESTax26_escalaEstatal : ESTax26.escalaEstatal = [⟨0, 0, 950⟩, ⟨1245000, 118275, 1200⟩, ⟨2020000, 211275, 1500⟩, ⟨3520000, 436275, 1850⟩, ⟨6000000, 895075, 2250⟩, ⟨30000000, 6295075, 2450⟩] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 287193), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 66.1 1.º (version of Ley 7/2024, from 1.1.2025): "Base liquidable del ahorro – Hasta euros Cuota íntegra – Euros Resto base liquidable del ahorro – Hasta euros Tipo aplicable – Porcentaje 0 0 6.000 9,5 6.000,00 570 44.000 10,5 50.000,00 5.190 150.000 11,5 200.000,00 22.440 100.000 13,5 300.000,00 35.940 En adelante 15". Reviewed. -/
theorem anchor_ESTax26_escalaAhorroEstatal : ESTax26.escalaAhorroEstatal = [⟨0, 0, 950⟩, ⟨600000, 57000, 1050⟩, ⟨5000000, 519000, 1150⟩, ⟨20000000, 2244000, 1350⟩, ⟨30000000, 3594000, 1500⟩] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 268241), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 57.1: "El mínimo del contribuyente será, con carácter general, de 5.550 euros anuales. 2. Cuando el contribuyente tenga una edad superior a 65 años, el mínimo se aumentará en 1.150 euros anuales. Si la edad es superior a 75 años, el mínimo se aumentará adicionalmente en 1.400 euros anuales" -- text 5550 x 100 = 555000. Reviewed. -/
theorem anchor_ESTax26_minContribuyente : ESTax26.minContribuyente = 555000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 268241), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 57.2: "El mínimo del contribuyente será, con carácter general, de 5.550 euros anuales. 2. Cuando el contribuyente tenga una edad superior a 65 años, el mínimo se aumentará en 1.150 euros anuales. Si la edad es superior a 75 años, el mínimo se aumentará adicionalmente en 1.400 euros anuales" -- text 1150 x 100 = 115000. Reviewed. -/
theorem anchor_ESTax26_minMas65 : ESTax26.minMas65 = 115000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 268241), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 57.2: "El mínimo del contribuyente será, con carácter general, de 5.550 euros anuales. 2. Cuando el contribuyente tenga una edad superior a 65 años, el mínimo se aumentará en 1.150 euros anuales. Si la edad es superior a 75 años, el mínimo se aumentará adicionalmente en 1.400 euros anuales" -- text 1400 x 100 = 140000. Reviewed. -/
theorem anchor_ESTax26_minMas75 : ESTax26.minMas75 = 140000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 269942), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 58.1: "2.400 euros anuales por el primero. 2.700 euros anuales por el segundo. 4.000 euros anuales por el tercero. 4.500 euros anuales por el cuarto y siguientes.". Reviewed. -/
theorem anchor_ESTax26_minDesc : ESTax26.minDesc = [240000, 270000, 400000, 450000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 270481), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 58.2: "Cuando el descendiente sea menor de tres años, el mínimo a que se refiere el apartado 1 anterior se aumentará en 2.800 euros anuales" -- text 2800 x 100 = 280000. Reviewed. -/
theorem anchor_ESTax26_minDescMenor3 : ESTax26.minDescMenor3 = 280000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 120373), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 19.2 f): "f) En concepto de otros gastos distintos de los anteriores, 2.000 euros anuales". Reviewed. -/
theorem anchor_ESTax26_otrosGastos : ESTax26.otrosGastos = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 121812), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20 (RDL 4/2024, from 1.1.2024): "Los contribuyentes con rendimientos netos del trabajo inferiores a 19.747,5 euros siempre que no tengan rentas, excluidas las exentas, distintas de las del trabajo superiores a 6.500 euros, minorarán el rendimiento neto del trabajo en las siguientes cuantías: a) Contribuyentes con rendimientos netos del trabajo iguales o inferiores a 14.852 euros: 7.302 euros anuales." -- text 19747.5 x 100 = 1974750. Reviewed. -/
theorem anchor_ESTax26_r20Limite : ESTax26.r20Limite = 1974750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 121812), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20: "Los contribuyentes con rendimientos netos del trabajo inferiores a 19.747,5 euros siempre que no tengan rentas, excluidas las exentas, distintas de las del trabajo superiores a 6.500 euros, minorarán el rendimiento neto del trabajo en las siguientes cuantías: a) Contribuyentes con rendimientos netos del trabajo iguales o inferiores a 14.852 euros: 7.302 euros anuales." -- text 6500 x 100 = 650000. Reviewed. -/
theorem anchor_ESTax26_r20Otras : ESTax26.r20Otras = 650000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 121812), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20 a): "Los contribuyentes con rendimientos netos del trabajo inferiores a 19.747,5 euros siempre que no tengan rentas, excluidas las exentas, distintas de las del trabajo superiores a 6.500 euros, minorarán el rendimiento neto del trabajo en las siguientes cuantías: a) Contribuyentes con rendimientos netos del trabajo iguales o inferiores a 14.852 euros: 7.302 euros anuales." -- text 14852 x 100 = 1485200. Reviewed. -/
theorem anchor_ESTax26_r20T1 : ESTax26.r20T1 = 1485200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 121812), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20 a): "Los contribuyentes con rendimientos netos del trabajo inferiores a 19.747,5 euros siempre que no tengan rentas, excluidas las exentas, distintas de las del trabajo superiores a 6.500 euros, minorarán el rendimiento neto del trabajo en las siguientes cuantías: a) Contribuyentes con rendimientos netos del trabajo iguales o inferiores a 14.852 euros: 7.302 euros anuales." -- text 7302 x 100 = 730200. Reviewed. -/
theorem anchor_ESTax26_r20Max : ESTax26.r20Max = 730200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 122291), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20 b): "17.673,52 euros: 7.302 euros menos el resultado de multiplicar por 1,75 la diferencia" -- text 17673.52 x 100 = 1767352. Reviewed. -/
theorem anchor_ESTax26_r20T2 : ESTax26.r20T2 = 1767352 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 122291), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20 b) (coefficient 1,75 in hundredths): "17.673,52 euros: 7.302 euros menos el resultado de multiplicar por 1,75 la diferencia" -- text 1.75 x 100 = 175. Reviewed. -/
theorem anchor_ESTax26_r20K1 : ESTax26.r20K1 = 175 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 122434), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20 c): "c) Contribuyentes con rendimientos netos del trabajo comprendidos entre 17.673,52 y 19.747,5 euros: 2.364,34 euros menos el resultado de multiplicar por 1,14 la diferencia" -- text 2364.34 x 100 = 236434. Reviewed. -/
theorem anchor_ESTax26_r20Mid : ESTax26.r20Mid = 236434 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 122434), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20 c) (coefficient 1,14 in hundredths): "c) Contribuyentes con rendimientos netos del trabajo comprendidos entre 17.673,52 y 19.747,5 euros: 2.364,34 euros menos el resultado de multiplicar por 1,14 la diferencia" -- text 1.14 x 100 = 114. Reviewed. -/
theorem anchor_ESTax26_r20K2 : ESTax26.r20K2 = 114 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 252140), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 52.1 a): "a) El 30 por 100 de la suma de los rendimientos netos del trabajo y de actividades económicas percibidos individualmente en el ejercicio. b) 1.500 euros anuales." -- text 30 x 100 = 3000. Reviewed. -/
theorem anchor_ESTax26_ppLimitePct : ESTax26.ppLimitePct = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 252140), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 52.1 b): "a) El 30 por 100 de la suma de los rendimientos netos del trabajo y de actividades económicas percibidos individualmente en el ejercicio. b) 1.500 euros anuales." -- text 1500 x 100 = 150000. Reviewed. -/
theorem anchor_ESTax26_ppLimite : ESTax26.ppLimite = 150000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 350661), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 84.2 3.º: "se reducirá en 3.400 euros anuales" -- text 3400 x 100 = 340000. Reviewed. -/
theorem anchor_ESTax26_redConjunta : ESTax26.redConjunta = 340000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 351189), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 84.2 4.º: "se reducirá en 2.150 euros anuales" -- text 2150 x 100 = 215000. Reviewed. -/
theorem anchor_ESTax26_redMonoparental : ESTax26.redMonoparental = 215000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 335605), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 81.1: "hasta en 1.200 euros anuales por cada hijo menor de tres años" -- text 1200 x 100 = 120000. Reviewed. -/
theorem anchor_ESTax26_maternidad : ESTax26.maternidad = 120000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 340742), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 81 bis.1 c): "que forme parte de una familia numerosa conforme a la Ley 40/2003, de 18 de noviembre , de Protección a las Familias Numerosas, o por ser un ascendiente separado legalmente, o sin vínculo matrimonial, con dos hijos sin derecho a percibir anualidades por alimentos y por los que tenga derecho a la totalidad del mínimo previsto en el artículo 58 de esta Ley, hasta 1.200 eur" -- text 1200 x 100 = 120000. Reviewed. -/
theorem anchor_ESTax26_famNum : ESTax26.famNum = 120000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 341406), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 81 bis.1: "se incrementará hasta en 600 euros anuales por cada uno de los hijos que formen parte de la familia numerosa que exceda del número mínimo" -- text 600 x 100 = 60000. Reviewed. -/
theorem anchor_ESTax26_famNumHijoExtra : ESTax26.famNumHijoExtra = 60000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 12401), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 1: "0 0 13.362,22 8,50 13.362,22 1.135,79 5.642,41 10,70 19.004,63 1.739,53 16.421,05 12,80 35.425,68 3.841,42 21.894,72 17,40 57.320,40 7.651,10 en adelante 20,50". Reviewed. -/
theorem anchor_ESTax26_escalaMadrid : ESTax26.escalaMadrid = [⟨0, 0, 850⟩, ⟨1336222, 113579, 1070⟩, ⟨1900463, 173953, 1280⟩, ⟨3542568, 384142, 1740⟩, ⟨5732040, 765110, 2050⟩] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 14890), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 2 a): "a) El mínimo del contribuyente será, con carácter general, de 5.956,65 euros anuales. b) Cuando el contribuyente tenga una edad superior a 65 años, el mínimo se aumentará en 1.234,26 euros anuales. Si la edad es superior a 75 años, el mínimo se aumentará adicionalmente en 1.502,58 euros anuales." -- text 5956.65 x 100 = 595665. Reviewed. -/
theorem anchor_ESTax26_minContribuyenteMad : ESTax26.minContribuyenteMad = 595665 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 14890), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 2 b): "a) El mínimo del contribuyente será, con carácter general, de 5.956,65 euros anuales. b) Cuando el contribuyente tenga una edad superior a 65 años, el mínimo se aumentará en 1.234,26 euros anuales. Si la edad es superior a 75 años, el mínimo se aumentará adicionalmente en 1.502,58 euros anuales." -- text 1234.26 x 100 = 123426. Reviewed. -/
theorem anchor_ESTax26_minMas65Mad : ESTax26.minMas65Mad = 123426 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 14890), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 2 b): "a) El mínimo del contribuyente será, con carácter general, de 5.956,65 euros anuales. b) Cuando el contribuyente tenga una edad superior a 65 años, el mínimo se aumentará en 1.234,26 euros anuales. Si la edad es superior a 75 años, el mínimo se aumentará adicionalmente en 1.502,58 euros anuales." -- text 1502.58 x 100 = 150258. Reviewed. -/
theorem anchor_ESTax26_minMas75Mad : ESTax26.minMas75Mad = 150258 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 16432), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 2 bis: "a) 2.575,85 euros anuales por el primer descendiente que genere derecho a la aplicación del mínimo por descendientes. b) 2.897,83 euros anuales por el segundo. c) 4.400 euros anuales por el tercero. d) 4.950 euros anuales por el cuarto y siguientes. Cuando el descendiente sea menor de tres años, la cuantía que corresponda al mínimo por descendientes, de las indicadas en este artículo, se aumentará". Reviewed. -/
theorem anchor_ESTax26_minDescMad : ESTax26.minDescMad = [257585, 289783, 440000, 495000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 16432), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 2 bis: "a) 2.575,85 euros anuales por el primer descendiente que genere derecho a la aplicación del mínimo por descendientes. b) 2.897,83 euros anuales por el segundo. c) 4.400 euros anuales por el tercero. d) 4.950 euros anuales por el cuarto y siguientes. Cuando el descendiente sea menor de tres años, la cuantía que corresponda al mínimo por descendientes, de las indicadas en este artículo, se aumentará" -- text 3005.16 x 100 = 300516. Reviewed. -/
theorem anchor_ESTax26_minDescMenor3Mad : ESTax26.minDescMenor3Mad = 300516 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 25432), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 4.1: "Los contribuyentes podrán deducir 721,70 euros por cada hijo nacido o adoptado" -- text 721.70 x 100 = 72170. Reviewed. -/
theorem anchor_ESTax26_madNacimiento : ESTax26.madNacimiento = 72170 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 84992), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 18.1: "no sea superior a 30.930 euros en tributación individual o a 37.322,20 euros en tributación conjunta" -- text 30930 x 100 = 3093000. Reviewed. -/
theorem anchor_ESTax26_madLimInd : ESTax26.madLimInd = 3093000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 84992), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 18.1: "no sea superior a 30.930 euros en tributación individual o a 37.322,20 euros en tributación conjunta" -- text 37322.20 x 100 = 3732220. Reviewed. -/
theorem anchor_ESTax26_madLimConj : ESTax26.madLimConj = 3732220 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 85264), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 18.1: "cuando la suma de las bases imponibles de todos los miembros de la unidad familiar de la que el contribuyente pueda formar parte sea superior a 61.860 euros" -- text 61860 x 100 = 6186000. Reviewed. -/
theorem anchor_ESTax26_madLimUnidad : ESTax26.madLimUnidad = 6186000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 69485), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 14: "cuya suma de bases imponibles no sea superior a 24.744 euros podrán aplicar una deducción del 10 por 100" -- text 24744 x 100 = 2474400. Reviewed. -/
theorem anchor_ESTax26_madFam2Lim : ESTax26.madFam2Lim = 2474400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 69485), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 14: "cuya suma de bases imponibles no sea superior a 24.744 euros podrán aplicar una deducción del 10 por 100". Reviewed. -/
theorem anchor_ESTax26_madFam2Pct : ESTax26.madFam2Pct = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley49_2002_boe_20261211.txt (sha256 77a12f9caca0bdf4, offset 60892), in force: Ley 49/2002 art. 19.1, BOE texto consolidado (última actualización 20/12/2023; RDL 6/2023 version, from 1.1.2024): "250 euros. 80 Resto base de deducción. 40" -- text 250 x 100 = 25000. Reviewed. -/
theorem anchor_ESTax26_donTramo : ESTax26.donTramo = 25000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley49_2002_boe_20261211.txt (sha256 77a12f9caca0bdf4, offset 60892), in force: Ley 49/2002 art. 19.1, BOE texto consolidado (última actualización 20/12/2023; RDL 6/2023 version, from 1.1.2024): "250 euros. 80 Resto base de deducción. 40" -- text 80 x 100 = 8000. Reviewed. -/
theorem anchor_ESTax26_donR1 : ESTax26.donR1 = 8000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley49_2002_boe_20261211.txt (sha256 77a12f9caca0bdf4, offset 60892), in force: Ley 49/2002 art. 19.1, BOE texto consolidado (última actualización 20/12/2023; RDL 6/2023 version, from 1.1.2024): "250 euros. 80 Resto base de deducción. 40" -- text 40 x 100 = 4000. Reviewed. -/
theorem anchor_ESTax26_donR2 : ESTax26.donR2 = 4000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pjc297_2026_boe_20261211.txt (sha256 88d1d9edde6dff15, offset 15105), in force: Orden PJC/297/2026 (BOE-A-2026-7296), cotización 2026, from 1.1.2026, art. 4 a): "el 28,30 por ciento, del que el 23,60 por ciento será a cargo de la empresa y el 4,70 por ciento, a cargo de la persona trabajadora" -- text 4.70 x 100 = 470. Reviewed. -/
theorem anchor_ESTax26_ssCC : ESTax26.ssCC = 470 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pjc297_2026_boe_20261211.txt (sha256 88d1d9edde6dff15, offset 103996), in force: Orden PJC/297/2026 (BOE-A-2026-7296), cotización 2026, from 1.1.2026, art. 33.2 a) 1.º (contratación indefinida): "7,05 por ciento, del que el 5,5 por ciento será a cargo de la empresa y el 1,55 por ciento, a cargo de la persona trabajadora" -- text 1.55 x 100 = 155. Reviewed. -/
theorem anchor_ESTax26_ssDesempleo : ESTax26.ssDesempleo = 155 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pjc297_2026_boe_20261211.txt (sha256 88d1d9edde6dff15, offset 107432), in force: Orden PJC/297/2026 (BOE-A-2026-7296), cotización 2026, from 1.1.2026, art. 33.2 c): "c) Formación profesional: el 0,70 por ciento, del que el 0,60 por ciento será a cargo de la empresa y el 0,10 por ciento, a cargo de la persona trabajadora". Reviewed. -/
theorem anchor_ESTax26_ssFP : ESTax26.ssFP = 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_bloque_da15_20261211.txt (sha256 00a99e60d20eac10, offset 1989), in force: LIRPF DA 61.ª version of RDL 5/2026 art. 28 (BOE API block da-15, fecha_vigencia 20260220, effects 1.1.2026; superseded from 1.1.2027 by RDL 38/2026): "a) cuando los rendimientos íntegros del trabajo a los que se refiere este apartado sean iguales o inferiores a 17.094 euros anuales: 590,89 euros anuales. b) cuando los rendimientos íntegros del trabajo a los que se refiere este apartado estén comprendidos entre 17.094 euros anuales y 20.048,45 euros anuales: 590,89 euros menos el resultado de multiplicar por 0,2 la diferencia". Reviewed. -/
theorem anchor_ESTax26_smiAmount2026_bounds : ESTax26.smiAmount2026 1709400 650000 = 59089 ∧ ESTax26.smiAmount2026 1809400 650000 = 59089 - 1000 * 100 * 2 / 10 ∧ ESTax26.smiAmount2026 2004845 650000 = 0 ∧ ESTax26.smiAmount2026 1709400 650001 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pjc297_2026_boe_20261211.txt (sha256 88d1d9edde6dff15, offset 13134), in force: Orden PJC/297/2026 (BOE-A-2026-7296), cotización 2026, from 1.1.2026, art. 2.1 (annual = 12 monthly topes); MEI art. 16: 0,15 % worker: "El tope máximo de la base de cotización al Régimen General de la Seguridad Social será, desde el 1 de enero de 2026, de 5.101,20 euros mensuales". Reviewed. -/
theorem anchor_ESTax26_yp2026_ss : ESTax26.yp2026.baseMaxima = 12 * 510120 ∧ ESTax26.yp2026.ssMEI = 15 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pjc297_2026_boe_20261211.txt (sha256 88d1d9edde6dff15, offset 53594), in force: Orden PJC/297/2026 (BOE-A-2026-7296), cotización 2026, from 1.1.2026, art. 16 (MEI 2026): "del que el 0,75 por ciento será a cargo del empleador y el 0,15 por ciento, a cargo de la persona trabajadora". Reviewed. -/
theorem anchor_ESTax26_yp2026_ssMEI : ESTax26.yp2026.ssMEI = 15 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pjc297_2026_boe_20261211.txt (sha256 88d1d9edde6dff15, offset 13134), in force: Orden PJC/297/2026 (BOE-A-2026-7296), cotización 2026, from 1.1.2026, art. 2.1: annual 12 x 5.101,20 = 61.214,40, whole euros down: "El tope máximo de la base de cotización al Régimen General de la Seguridad Social será, desde el 1 de enero de 2026, de 5.101,20 euros mensuales". Reviewed. -/
theorem anchor_EsGlobal_Y2026_Social_cap26 : EsGlobal.Y2026.Social.cap26 = 12 * 510120 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pjc297_2026_boe_20261211.txt (sha256 88d1d9edde6dff15, offset 53594), in force: Orden PJC/297/2026 (BOE-A-2026-7296), cotización 2026, from 1.1.2026, art. 16 (MEI employer 2026): "del que el 0,75 por ciento será a cargo del empleador y el 0,15 por ciento, a cargo de la persona trabajadora". Reviewed. -/
theorem anchor_EsGlobal_Y2026_Social_c3_26 : EsGlobal.Y2026.Social.c3_26.sched = TaxKernel.Schedule.flat 75 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pjc297_2026_boe_20261211.txt (sha256 88d1d9edde6dff15, offset 15105), in force: Orden PJC/297/2026 (BOE-A-2026-7296), cotización 2026, from 1.1.2026, art. 4 a) (c0_26 = c0 with the 2026 ceiling): "el 28,30 por ciento, del que el 23,60 por ciento será a cargo de la empresa". Reviewed. -/
theorem anchor_EsGlobal_Social_c0_rate : EsGlobal.Social.c0.sched = TaxKernel.Schedule.flat 2360 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pjc297_2026_boe_20261211.txt (sha256 88d1d9edde6dff15, offset 103996), in force: Orden PJC/297/2026 (BOE-A-2026-7296), cotización 2026, from 1.1.2026, art. 33.2 a) 1.º (c1_26 = c1 with the 2026 ceiling): "7,05 por ciento, del que el 5,5 por ciento será a cargo de la empresa". Reviewed. -/
theorem anchor_EsGlobal_Social_c1_rate : EsGlobal.Social.c1.sched = TaxKernel.Schedule.flat 550 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pjc297_2026_boe_20261211.txt (sha256 88d1d9edde6dff15, offset 107432), in force: Orden PJC/297/2026 (BOE-A-2026-7296), cotización 2026, from 1.1.2026, art. 33.2 c) (c2_26 = c2 with the 2026 ceiling): "c) Formación profesional: el 0,70 por ciento, del que el 0,60 por ciento será a cargo de la empresa". Reviewed. -/
theorem anchor_EsGlobal_Social_c2_rate : EsGlobal.Social.c2.sched = TaxKernel.Schedule.flat 60 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lis_boe_20261211.txt (sha256 947c4dda1f90f222, offset 220229), in force: Ley 27/2014 (LIS), BOE texto consolidado (read 2026-12-11), art. 29.1 (general rate, used by cit26 for 2026): "El tipo general de gravamen para los contribuyentes de este Impuesto será el 25 por ciento". Reviewed. -/
theorem anchor_EsGlobal_Corporate_cit_general : EsGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lis_boe_20261211.txt (sha256 947c4dda1f90f222, offset 707734), in force: Ley 27/2014 (LIS), BOE texto consolidado (read 2026-12-11), DT 44.ª 2 a) (periods starting in 2026, cifra de negocios < 1 millón): "i) Por la parte de base imponible comprendida entre 0 y 50.000 euros, al tipo del 19 por ciento. ii) Por la parte de base imponible restante, al tipo del 21 por ciento.". Reviewed. -/
theorem anchor_EsGlobal_Y2026_Corporate_cit26 : EsGlobal.Y2026.Corporate.cit26.smallSched = TaxKernel.Schedule.ofList [(0, 1900), (50000, 2100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lis_boe_20261211.txt (sha256 947c4dda1f90f222, offset 708397), in force: Ley 27/2014 (LIS), BOE texto consolidado (read 2026-12-11), DT 44.ª 2 b) (periods starting in 2026): "b) Las entidades que cumplan las previsiones previstas en el artículo 101 de esta ley tributarán al 23 %". Reviewed. -/
theorem anchor_EsGlobal_Y2026_Corporate_citErd26 : EsGlobal.Y2026.Corporate.citErd26.sched = TaxKernel.Schedule.flat 2300 ∧ EsGlobal.Y2026.Corporate.citErd26.smallSched = TaxKernel.Schedule.flat 2300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 268238), in force: Ley 35/2006 (LIRPF), BOE consolidated text fetched 11 Dec 2026, in force 2026; art. 57: "1. El mínimo del contribuyente será, con carácter general, de 5.550 euros anuales. 2. Cuando el contribuyente tenga una edad superior a 65 años, el mínimo se aumentará en 1.150 euros anuales. Si la edad es superior a 75 años, el mínimo se aumentará adicionalmente en 1.400 euros anuales.". Reviewed. -/
theorem anchor_ESTax26_minPersonal : ESTax26.minPersonal 40 = 555000 ∧ ESTax26.minPersonal 65 = 555000 ∧ ESTax26.minPersonal 66 = 555000 + 115000 ∧ ESTax26.minPersonal 76 = 555000 + 115000 + 140000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 14890), in force: Comunidad de Madrid DLeg 1/2010, art. 2 as amended by Ley 13/2023 (BOE consolidated text fetched 11 Dec 2026 by A1), in force 2026: "a) El mínimo del contribuyente será, con carácter general, de 5.956,65 euros anuales. b) Cuando el contribuyente tenga una edad superior a 65 años, el mínimo se aumentará en 1.234,26 euros anuales. Si la edad es superior a 75 años, el mínimo se aumentará adicionalmente en 1.502,58 euros anuales.". Reviewed. -/
theorem anchor_ESTax26_minPersonalMad : ESTax26.minPersonalMad 40 = 595665 ∧ ESTax26.minPersonalMad 66 = 595665 + 123426 ∧ ESTax26.minPersonalMad 76 = 595665 + 123426 + 150258 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/boe_pjc297_2026.a6.txt (sha256 571394f04c4cd9ab, offset 55026), in force: Orden PJC/297/2026 (BOE), cotización 2026, in force from 1.1.2026; art. 17.1 (worker shares, annualised bands): "a) El 1,15 por ciento a la parte de la retribución comprendida entre 5.101,21 euros y 5.611,32 euros, siendo el 0,96 por ciento a cargo de la empresa y el 0,19 por ciento a cargo de la persona trabajadora. b) El 1,25 por ciento a la parte de la retribución comprendida entre 5.611,33 euros y 7.651,80 euros, siendo el 1,04 por ciento a cargo de la empresa y el 0,21 por ciento a cargo de la persona t". Reviewed. -/
theorem anchor_ESTax26_ssSolidaridad26 : ESTax26.ssSolidaridad26 (12 * 510120) = 0 ∧ ESTax26.ssSolidaridad26 (12 * 561132) = 1163 ∧ ESTax26.ssSolidaridad26 (12 * 765180) = 1163 + 5142 ∧ ESTax26.ssSolidaridad26 (12 * 765180 + 1000000) = 1163 + 5142 + 2400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/boe_pjc297_2026.a6.txt (sha256 571394f04c4cd9ab, offset 14153), in force: Orden PJC/297/2026 (BOE), cotización 2026, in force from 1.1.2026; art. 3 (bases mínimas, groups 1-7, x 12): "| 1 | Ingenieros y Licenciados. Personal de alta dirección no incluido en el artículo 1.3.c) del Estatuto de los Trabajadores. | 1.989,30 | 5.101,20 | 2 | Ingenieros Técnicos, Peritos y Ayudantes Titulados. | 1.649,70 | 5.101,20 | 3 | Jefes Administrativos y de Taller. | 1.435,20 | 5.101,20 | 4 | Ayudantes no Titulados. | 1.424,40 | 5.101,20". Reviewed. -/
theorem anchor_EsGlobal_Y2026_Social_commonFloorCents26 : EsGlobal.Y2026.Social.commonFloorCents26 1 = 12 * 198930 ∧ EsGlobal.Y2026.Social.commonFloorCents26 2 = 12 * 164970 ∧ EsGlobal.Y2026.Social.commonFloorCents26 3 = 12 * 143520 ∧ EsGlobal.Y2026.Social.commonFloorCents26 4 = 12 * 142440 ∧ EsGlobal.Y2026.Social.commonFloorCents26 7 = 12 * 142440 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rirpf_boe_20261211.txt (sha256 77da0d3120bc0632, offset 307777), in force: RD 439/2007 (RIRPF), BOE consolidated text fetched 11 Dec 2026, in force 2026; art. 85.1 1.º: "| 0,00 | 0,00 | 12.450,00 | 19,00 | 12.450,00 | 2.365,50 | 7.750,00 | 24,00 | 20.200,00 | 4.225,50 | 15.000,00 | 30,00 | 35.200,00 | 8.725,50 | 24.800,00 | 37,00 | 60.000,00 | 17.901,50 | 240.000,00 | 45,00 | 300.000,00 | 125.901,50 | En adelante | 47,00". Reviewed. -/
theorem anchor_ESTax26_escalaRetencion : ESTax26.escalaRetencion = [⟨0, 0, 1900⟩, ⟨1245000, 236550, 2400⟩, ⟨2020000, 422550, 3000⟩, ⟨3520000, 872550, 3700⟩, ⟨6000000, 1790150, 4500⟩, ⟨30000000, 12590150, 4700⟩] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rirpf_boe_20261211.txt (sha256 77da0d3120bc0632, offset 295160), in force: RD 439/2007 (RIRPF), BOE consolidated text fetched 11 Dec 2026, in force 2026; art. 81.1: "| 1.ª Contribuyente soltero, viudo, divorciado o separado legalmente. | – | 17.644 | 18.694 | 2.ª Contribuyente cuyo cónyuge no obtenga rentas superiores a 1.500 euros anuales, excluidas las exentas. | 17.197 | 18.130 | 19.262 | 3.ª Otras situaciones. | 15.876 | 16.342 | 16.867". Reviewed. -/
theorem anchor_ESTax26_limiteExcluyente : ESTax26.limiteExcluyente 1 0 = none ∧ ESTax26.limiteExcluyente 1 1 = some 1764400 ∧ ESTax26.limiteExcluyente 1 2 = some 1869400 ∧ ESTax26.limiteExcluyente 2 0 = some 1719700 ∧ ESTax26.limiteExcluyente 2 1 = some 1813000 ∧ ESTax26.limiteExcluyente 2 3 = some 1926200 ∧ ESTax26.limiteExcluyente 3 0 = some 1587600 ∧ ESTax26.limiteExcluyente 3 1 = some 1634200 ∧ ESTax26.limiteExcluyente 3 2 = some 1686700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/trlirnr_boe_20261211.txt (sha256 ea75bb8a3cbbe87f, offset 101673), in force: RDLeg 5/2004 (TRLIRNR), BOE consolidated text fetched 11 Dec 2026, art. 25.1 b), in force 2026: "| Importe anual pensión hasta – Euros | Cuota – Euros | Resto pensión hasta – Euros | Tipo aplicable – Porcentaje | 0 | 0 | 12.000 | 8 | 12.000 | 960 | 6.700 | 30 | 18.700 | 2.970 | En adelante | 40". Reviewed. -/
theorem anchor_EsGlobal_Y2026_irnrPension : EsGlobal.Y2026.irnrPension 1200000 = 96000 ∧ EsGlobal.Y2026.irnrPension 1870000 = 297000 ∧ EsGlobal.Y2026.irnrPension 2000000 = 297000 + 52000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/boe_pjc297_2026.a6.txt (sha256 571394f04c4cd9ab, offset 50262), in force: Orden PJC/297/2026 art. 15.1 (Sistema Especial para Empleados de Hogar, from 1.1.2026); tramo 8 = retribución, capped at the tope 5.101,20 (art. 3): "| Tramo | Retribución mensual – Euros/mes | Base de cotización – Euros/mes | 1.º | | | Hasta | 329,00 | 306,00 | 2.º | Desde | 329,01 | Hasta | 510,00 | 436,00 | 3.º | Desde | 510,01 | Hasta | 693,00 | 602,00 | 4.º | Desde | 693,01 | Hasta | 877,00 | 785,00 | 5.º | Desde | 877,01 | Hasta | 1.061,00 | 970,00 | 6.º | Desde | 1.061,01 | Hasta | 1.242,00 | 1.151,00 | 7.º | Desde | 1.242,01 | Hasta | 1". Reviewed. -/
theorem anchor_EsGlobal_Y2026_Hogar_base : EsGlobal.Y2026.Hogar.base 32900 = 30600 ∧ EsGlobal.Y2026.Hogar.base 32901 = 43600 ∧ EsGlobal.Y2026.Hogar.base 51000 = 43600 ∧ EsGlobal.Y2026.Hogar.base 69300 = 60200 ∧ EsGlobal.Y2026.Hogar.base 87700 = 78500 ∧ EsGlobal.Y2026.Hogar.base 106100 = 97000 ∧ EsGlobal.Y2026.Hogar.base 124200 = 115100 ∧ EsGlobal.Y2026.Hogar.base 142440 = 142440 ∧ EsGlobal.Y2026.Hogar.base 200000 = 200000 ∧ EsGlobal.Y2026.Hogar.base 600000 = 510120 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/trlirnr_boe_20261211.txt (sha256 ea75bb8a3cbbe87f, offset 102563), in force: TRLIRNR (RDLeg. 5/2004) art. 25.1, BOE consolidated text read 11 Dec 2026 f) 1.º-2.º: "f) El 19 por ciento cuando se trate de: 1.º Dividendos y otros rendimientos derivados de la participación en los fondos propios de una entidad. 2.º Intereses y otros rendimientos obtenidos por la cesión a terceros de capitales propios.". Reviewed. -/
theorem anchor_EsGlobal_Corporate_wht_f : (EsGlobal.Corporate.wht.rules.take 2).map (·.rateBp) = [1900, 1900] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/trlirnr_boe_20261211.txt (sha256 ea75bb8a3cbbe87f, offset 100806), in force: TRLIRNR (RDLeg. 5/2004) art. 25.1, BOE consolidated text read 11 Dec 2026 a) (royalties: general rate): "Artículo 25. Cuota tributaria. 1. La cuota tributaria se obtendrá aplicando a la base imponible determinada conforme al artículo anterior, los siguientes tipos de gravamen: a) Con carácter general el 24 por 100. No obstante, el tipo de gravamen será el 19 por ciento cuando se trate de contribuyentes". Reviewed. -/
theorem anchor_EsGlobal_Corporate_wht_a : (EsGlobal.Corporate.wht.rules.drop 2).map (·.rateBp) = [2400] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/trlirnr_boe_20261211.txt (sha256 ea75bb8a3cbbe87f, offset 100806), in force: TRLIRNR (RDLeg. 5/2004) art. 25.1, BOE consolidated text read 11 Dec 2026 a): "Artículo 25. Cuota tributaria. 1. La cuota tributaria se obtendrá aplicando a la base imponible determinada conforme al artículo anterior, los siguientes tipos de gravamen: a) Con carácter general el 24 por 100. No obstante, el tipo de gravamen será el 19 por ciento cuando se trate de contribuyentes". Reviewed. -/
theorem anchor_EsGlobal_Corporate_p8wht2 : EsGlobal.Corporate.p8wht2.rules.map (·.rateBp) = [2400] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/trlirnr_boe_20261211.txt (sha256 ea75bb8a3cbbe87f, offset 100806), in force: TRLIRNR (RDLeg. 5/2004) art. 25.1, BOE consolidated text read 11 Dec 2026 a): "Artículo 25. Cuota tributaria. 1. La cuota tributaria se obtendrá aplicando a la base imponible determinada conforme al artículo anterior, los siguientes tipos de gravamen: a) Con carácter general el 24 por 100. No obstante, el tipo de gravamen será el 19 por ciento cuando se trate de contribuyentes". Reviewed. -/
theorem anchor_EsGlobal_Cover_irnrRentDue : EsGlobal.Cover.irnrRentDue 100000 = 24000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/trlirnr_boe_20261211.txt (sha256 ea75bb8a3cbbe87f, offset 100806), in force: TRLIRNR (RDLeg. 5/2004) art. 25.1, BOE consolidated text read 11 Dec 2026 a) (24 %; 19 % for EU / EEA residents): "Artículo 25. Cuota tributaria. 1. La cuota tributaria se obtendrá aplicando a la base imponible determinada conforme al artículo anterior, los siguientes tipos de gravamen: a) Con carácter general el 24 por 100. No obstante, el tipo de gravamen será el 19 por ciento cuando se trate de contribuyentes". Reviewed. -/
theorem anchor_EsGlobal_CxxConcepts_nr : (EsGlobal.CxxConcepts.nr "2026").altBp = 1900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lip30_gl_20210101.txt (sha256 3a07aa30675c1b60, offset 557), in force: Ley 19/1991 (IP) art. 30.2 state scale, as amended by Ley 11/2020 (in force 2021-01-01, unchanged to 2026), Global law spain-law@4890c3fb from the BOE consolidated text https://www.boe.es/buscar/act.php?id=BOE-A-1991-14392; thresholds rounded to the whole euro (model unit), rates in bp; LAW FIX A11: the model had 2 674 000 for 2 673 999,01 (nearest euro 2 673 999): "| 0,00 167.129,45 334.252,88 668.499,75 1.336.999,51 2.673.999,01 5.347.998,03 10.695.996,06 | 0,00 334,26 835,63 2.506,86 8.523,36 25.904,35 71.362,33 183.670,29 | 167.129,45 167.123,43 334.246,87 668.499,76 1.336.999,50 2.673.999,02 5.347.998,03 En adelante | 0,2 0,3 0,5 0,9 1,3 1,7 2,1 3,5 |". Reviewed. -/
theorem anchor_A11_EsGlobal_Wealth_ipScale : EsGlobal.Wealth.ipScale = TaxKernel.Schedule.ofList [(0, 2 * 10), ((16712945 + 50) / 100, 3 * 10), ((33425288 + 50) / 100, 5 * 10), ((66849975 + 50) / 100, 9 * 10), ((133699951 + 50) / 100, 13 * 10), ((267399901 + 50) / 100, 17 * 10), ((534799803 + 50) / 100, 21 * 10), ((1069599606 + 50) / 100, 35 * 10)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lip28_gl_20110918.txt (sha256 512300ac47e704e5, offset 202), in force: Ley 19/1991 art. 28.Dos (state mínimo exento), as amended by RDL 13/2011 (in force 2011-09-18, unchanged to 2026), spain-law@a5a47941; Madrid's own mínimo (DLeg 1/2010 art. 19) is regional law, not in spain-law: "Dos. Si la Comunidad Autónoma no hubiese regulado el mínimo exento a que se refiere el apartado anterior, la base imponible se reducirá en 700.000 euros.". Reviewed. -/
theorem anchor_A11_EsGlobal_Wealth_ip_allowance : EsGlobal.Wealth.ip.allowance = 700000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lip4_gl_20220702.txt (sha256 6fffc87a44f4b631, offset 10577), in force: Ley 19/1991 art. 4.Nueve (vivienda habitual), state in force from 2022-07-02 (Ley 12/2022), unchanged to 2026, spain-law@5e6c3d63: "del Impuesto sobre la Renta de las Personas Físicas y de modificación parcial de las leyes de los Impuestos sobre Sociedades, sobre la Renta de no Residentes y sobre el Patrimonio, hasta un importe máximo de 300.000 euros.". Reviewed. -/
theorem anchor_A11_EsGlobal_Wealth_ip_home : EsGlobal.Wealth.ip.homeExempt = 300000 ∧ EsGlobal.Wealth.itsgf.homeExempt = 300000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itsgf3_gl_20231229.txt (sha256 a281ad15360927ad, offset 5907), in force: Ley 38/2022 art. 3.Once (ITSGF scale), state in force from 2023-12-29 (RDL 8/2023, which extends the tax until the review of regional financing), spain-law@c967c640, BOE https://www.boe.es/buscar/act.php?id=BOE-A-2022-22684; thresholds rounded to the whole euro: "| 0,00 | 0,00 | 3.000.000,00 | 0,00 | | 3.000.000,00 | 0,00 | 2.347.998,03 | 1,7 | | 5.347.998,03 | 39.915,97 | 5.347.998,03 | 2,1 | | 10.695.996,06 | 152.223,93 | En adelante | 3,5 |". Reviewed. -/
theorem anchor_A11_EsGlobal_Wealth_itsgf_scale : EsGlobal.Wealth.itsgf.sched = TaxKernel.Schedule.ofList [(0, 0), (3000000, 17 * 10), ((534799803 + 50) / 100, 21 * 10), ((1069599606 + 50) / 100, 35 * 10)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itsgf3_gl_20231229.txt (sha256 a281ad15360927ad, offset 5163), in force: Ley 38/2022 art. 3.Nueve (spain-law@c967c640, in force 2026): "Nueve. Base liquidable. La base imponible se reducirá, en concepto de mínimo exento, en 700.000 euros.". Reviewed. -/
theorem anchor_A11_EsGlobal_Wealth_itsgf_allowance : EsGlobal.Wealth.itsgf.allowance = 700000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisd21_gl_20020101.txt (sha256 61ee4f71b7ae2e86, offset 981), in force: Ley 29/1987 (ISD) art. 21.2 state scale, state in force from 2002-01-01, unchanged to 2026 (spain-law@ac93780c, BOE https://www.boe.es/buscar/act.php?id=BOE-A-1987-28141); rows (base from, cuota, rate) in cents and bp: "| 0,00 | | 7.993,46 | 7,65 | | 7.993,46 | 611,50 | 7.987,45 | 8,50 | | 15.980,91 | 1.290,43 | 7.987,45 | 9,35 | | 23.968,36 | 2.037,26 | 7.987,45 | 10,20 | | 31.955,81 | 2.851,98 | 7.987,45 | 11,05 | | 39.943,26 | 3.734,59 | 7.987,45 | 11,90 | | 47.930,72 | 4.685,10 | 7.987,45 | 12,75 | | 55.918,17 | 5.703,50 | 7.987,45 | 13,60 | | 63.905,62 | 6.789,79 | 7.987,45 | 14,45 | | 71.893,07 | 7.943,98 |". Reviewed. -/
theorem anchor_A11_EsGlobal_Wealth_isdStateRows : EsGlobal.Wealth.isdStateRows = [(0, 0, 765), (799346, 61150, 850), (1598091, 129043, 935), (2396836, 203726, 1020), (3195581, 285198, 1105), (3994326, 373459, 1190), (4793072, 468510, 1275), (5591817, 570350, 1360), (6390562, 678979, 1445), (7189307, 794398, 1530), (7988052, 916606, 1615), (11975767, 1560622, 1870), (15963483, 2306325, 2125), (23938913, 4001104, 2550), (39877754, 8065508, 2975), (79755508, 19929140, 3400)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/trlrhl95_gl_20040310.txt (sha256 6e8026d44ec1dfe3, offset 156), in force: TRLRHL (RDLeg 2/2004) art. 95.1 A) turismos, unchanged since 2004-03-10 (spain-law@1998c485, BOE https://www.boe.es/buscar/act.php?id=BOE-A-2004-4214), in force 2026; cents, whole caballos fiscales: "| A) Turismos: | | | De menos de ocho caballos fiscales | 12,62 | | De 8 hasta 11,99 caballos fiscales | 34,08 | | De 12 hasta 15,99 caballos fiscales | 71,94 | | De 16 hasta 19,99 caballos fiscales | 89,61 | | De 20 caballos fiscales en adelante | 112,00 |". Reviewed. -/
theorem anchor_A11_EsGlobal_Other_p10esIvtmT : (EsGlobal.Other.p10esIvtmT == TaxKernel.Global.QtyTable.ofCeilings [(7, 1262), (11, 3408), (15, 7194), (19, 8961)] 11200) = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lis101_gl_20150101.txt (sha256 5001eeb3597424d8, offset 128), in force: Ley 27/2014 (LIS) art. 101.1, unchanged since 2015-01-01 (spain-law@987b3092, BOE https://www.boe.es/buscar/act.php?id=BOE-A-2014-12328), in force 2026: "siempre que el importe neto de la cifra de negocios habida en el período impositivo inmediato anterior sea inferior a 10 millones de euros.". Reviewed. -/
theorem anchor_A11_EsGlobal_Y2026_erdTurnoverLimit : EsGlobal.Y2026.Req51ErdIntangible.erdTurnoverLimit = 10 * 1000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lis12_gl_20160617.txt (sha256 dbfc108a2d7a05a5, offset 3813), in force: LIS art. 12.2, state in force from 2016-06-17 (Ley 22/2015), unchanged to 2026 (spain-law@ab032bea): 'la veinteava parte': "La amortización del fondo de comercio será deducible con el límite anual máximo de la veinteava parte de su importe.". Reviewed. -/
theorem anchor_A11_EsGlobal_Y2026_ordinaryGoodwillDen : EsGlobal.Y2026.Req51ErdIntangible.ordinaryGoodwillDen = 20 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lis103_gl_20150101.txt (sha256 3020f6700cdeca30, offset 1532), in force: LIS art. 103.5, unchanged since 2015-01-01 (spain-law@987b3092), in force 2026: "podrán deducirse en un 150 por ciento del importe que resulte de aplicar dicho apartado." -- text 150 x 1 = 150. Reviewed. -/
theorem anchor_EsGlobal_Y2026_Req51ErdIntangible_erdMultiplierPct : EsGlobal.Y2026.Req51ErdIntangible.erdMultiplierPct = 150 := by decide
