import ESTax.Params

/-!
# ESTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 281773), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 63.1 1.º (table: no text_values, cells adjacent) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "0,00 0,00 12.450,00 9,50 12.450,00 1.182,75 7.750,00 12,00 20.200,00 2.112,75 15.000,00 15,00 35.200,00 4.362,75 24.800,00 18,50 60.000,00 8.950,75 240.000,00 22,50 300.000,00 62.950,75 En adelante 24,50". Reviewed. -/
theorem anchor_ESTax_escalaEstatal : ESTax.escalaEstatal = [⟨0, 0, 950⟩, ⟨1245000, 118275, 1200⟩, ⟨2020000, 211275, 1500⟩, ⟨3520000, 436275, 1850⟩, ⟨6000000, 895075, 2250⟩, ⟨30000000, 6295075, 2450⟩] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 287193), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 66.1 1.º (version of Ley 7/2024, from 1.1.2025) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "Base liquidable del ahorro – Hasta euros Cuota íntegra – Euros Resto base liquidable del ahorro – Hasta euros Tipo aplicable – Porcentaje 0 0 6.000 9,5 6.000,00 570 44.000 10,5 50.000,00 5.190 150.000 11,5 200.000,00 22.440 100.000 13,5 300.000,00 35.940 En adelante 15". Reviewed. -/
theorem anchor_ESTax_escalaAhorroEstatal : ESTax.escalaAhorroEstatal = [⟨0, 0, 950⟩, ⟨600000, 57000, 1050⟩, ⟨5000000, 519000, 1150⟩, ⟨20000000, 2244000, 1350⟩, ⟨30000000, 3594000, 1500⟩] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 268241), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 57.1 (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "El mínimo del contribuyente será, con carácter general, de 5.550 euros anuales. 2. Cuando el contribuyente tenga una edad superior a 65 años, el mínimo se aumentará en 1.150 euros anuales. Si la edad es superior a 75 años, el mínimo se aumentará adicionalmente en 1.400 euros anuales" -- text 5550 x 100 = 555000. Reviewed. -/
theorem anchor_ESTax_minContribuyente : ESTax.minContribuyente = 555000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 268241), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 57.2 (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "El mínimo del contribuyente será, con carácter general, de 5.550 euros anuales. 2. Cuando el contribuyente tenga una edad superior a 65 años, el mínimo se aumentará en 1.150 euros anuales. Si la edad es superior a 75 años, el mínimo se aumentará adicionalmente en 1.400 euros anuales" -- text 1150 x 100 = 115000. Reviewed. -/
theorem anchor_ESTax_minMas65 : ESTax.minMas65 = 115000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 268241), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 57.2 (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "El mínimo del contribuyente será, con carácter general, de 5.550 euros anuales. 2. Cuando el contribuyente tenga una edad superior a 65 años, el mínimo se aumentará en 1.150 euros anuales. Si la edad es superior a 75 años, el mínimo se aumentará adicionalmente en 1.400 euros anuales" -- text 1400 x 100 = 140000. Reviewed. -/
theorem anchor_ESTax_minMas75 : ESTax.minMas75 = 140000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 269942), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 58.1 (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "2.400 euros anuales por el primero. 2.700 euros anuales por el segundo. 4.000 euros anuales por el tercero. 4.500 euros anuales por el cuarto y siguientes.". Reviewed. -/
theorem anchor_ESTax_minDesc : ESTax.minDesc = [240000, 270000, 400000, 450000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 270481), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 58.2 (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "Cuando el descendiente sea menor de tres años, el mínimo a que se refiere el apartado 1 anterior se aumentará en 2.800 euros anuales" -- text 2800 x 100 = 280000. Reviewed. -/
theorem anchor_ESTax_minDescMenor3 : ESTax.minDescMenor3 = 280000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 120373), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 19.2 f) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "f) En concepto de otros gastos distintos de los anteriores, 2.000 euros anuales". Reviewed. -/
theorem anchor_ESTax_otrosGastos : ESTax.otrosGastos = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 121812), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20 (RDL 4/2024, from 1.1.2024) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "Los contribuyentes con rendimientos netos del trabajo inferiores a 19.747,5 euros siempre que no tengan rentas, excluidas las exentas, distintas de las del trabajo superiores a 6.500 euros, minorarán el rendimiento neto del trabajo en las siguientes cuantías: a) Contribuyentes con rendimientos netos del trabajo iguales o inferiores a 14.852 euros: 7.302 euros anuales." -- text 19747.5 x 100 = 1974750. Reviewed. -/
theorem anchor_ESTax_r20Limite : ESTax.r20Limite = 1974750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 121812), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20 (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "Los contribuyentes con rendimientos netos del trabajo inferiores a 19.747,5 euros siempre que no tengan rentas, excluidas las exentas, distintas de las del trabajo superiores a 6.500 euros, minorarán el rendimiento neto del trabajo en las siguientes cuantías: a) Contribuyentes con rendimientos netos del trabajo iguales o inferiores a 14.852 euros: 7.302 euros anuales." -- text 6500 x 100 = 650000. Reviewed. -/
theorem anchor_ESTax_r20Otras : ESTax.r20Otras = 650000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 121812), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20 a) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "Los contribuyentes con rendimientos netos del trabajo inferiores a 19.747,5 euros siempre que no tengan rentas, excluidas las exentas, distintas de las del trabajo superiores a 6.500 euros, minorarán el rendimiento neto del trabajo en las siguientes cuantías: a) Contribuyentes con rendimientos netos del trabajo iguales o inferiores a 14.852 euros: 7.302 euros anuales." -- text 14852 x 100 = 1485200. Reviewed. -/
theorem anchor_ESTax_r20T1 : ESTax.r20T1 = 1485200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 121812), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20 a) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "Los contribuyentes con rendimientos netos del trabajo inferiores a 19.747,5 euros siempre que no tengan rentas, excluidas las exentas, distintas de las del trabajo superiores a 6.500 euros, minorarán el rendimiento neto del trabajo en las siguientes cuantías: a) Contribuyentes con rendimientos netos del trabajo iguales o inferiores a 14.852 euros: 7.302 euros anuales." -- text 7302 x 100 = 730200. Reviewed. -/
theorem anchor_ESTax_r20Max : ESTax.r20Max = 730200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 122291), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20 b) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "17.673,52 euros: 7.302 euros menos el resultado de multiplicar por 1,75 la diferencia" -- text 17673.52 x 100 = 1767352. Reviewed. -/
theorem anchor_ESTax_r20T2 : ESTax.r20T2 = 1767352 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 122291), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20 b) (coefficient 1,75 in hundredths) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "17.673,52 euros: 7.302 euros menos el resultado de multiplicar por 1,75 la diferencia" -- text 1.75 x 100 = 175. Reviewed. -/
theorem anchor_ESTax_r20K1 : ESTax.r20K1 = 175 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 122434), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20 c) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "c) Contribuyentes con rendimientos netos del trabajo comprendidos entre 17.673,52 y 19.747,5 euros: 2.364,34 euros menos el resultado de multiplicar por 1,14 la diferencia" -- text 2364.34 x 100 = 236434. Reviewed. -/
theorem anchor_ESTax_r20Mid : ESTax.r20Mid = 236434 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 122434), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 20 c) (coefficient 1,14 in hundredths) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "c) Contribuyentes con rendimientos netos del trabajo comprendidos entre 17.673,52 y 19.747,5 euros: 2.364,34 euros menos el resultado de multiplicar por 1,14 la diferencia" -- text 1.14 x 100 = 114. Reviewed. -/
theorem anchor_ESTax_r20K2 : ESTax.r20K2 = 114 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 252140), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 52.1 a) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "a) El 30 por 100 de la suma de los rendimientos netos del trabajo y de actividades económicas percibidos individualmente en el ejercicio. b) 1.500 euros anuales." -- text 30 x 100 = 3000. Reviewed. -/
theorem anchor_ESTax_ppLimitePct : ESTax.ppLimitePct = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 252140), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 52.1 b) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "a) El 30 por 100 de la suma de los rendimientos netos del trabajo y de actividades económicas percibidos individualmente en el ejercicio. b) 1.500 euros anuales." -- text 1500 x 100 = 150000. Reviewed. -/
theorem anchor_ESTax_ppLimite : ESTax.ppLimite = 150000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 350661), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 84.2 3.º (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "se reducirá en 3.400 euros anuales" -- text 3400 x 100 = 340000. Reviewed. -/
theorem anchor_ESTax_redConjunta : ESTax.redConjunta = 340000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 351189), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 84.2 4.º (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "se reducirá en 2.150 euros anuales" -- text 2150 x 100 = 215000. Reviewed. -/
theorem anchor_ESTax_redMonoparental : ESTax.redMonoparental = 215000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 335605), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 81.1 (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "hasta en 1.200 euros anuales por cada hijo menor de tres años" -- text 1200 x 100 = 120000. Reviewed. -/
theorem anchor_ESTax_maternidad : ESTax.maternidad = 120000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 340742), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 81 bis.1 c) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "que forme parte de una familia numerosa conforme a la Ley 40/2003, de 18 de noviembre , de Protección a las Familias Numerosas, o por ser un ascendiente separado legalmente, o sin vínculo matrimonial, con dos hijos sin derecho a percibir anualidades por alimentos y por los que tenga derecho a la totalidad del mínimo previsto en el artículo 58 de esta Ley, hasta 1.200 eur" -- text 1200 x 100 = 120000. Reviewed. -/
theorem anchor_ESTax_famNum : ESTax.famNum = 120000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lirpf_boe_20261211.txt (sha256 c437815da07ef258, offset 341406), in force: LIRPF (Ley 35/2006), BOE texto consolidado (última actualización 25/11/2026), version in force throughout 2026, art. 81 bis.1 (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "se incrementará hasta en 600 euros anuales por cada uno de los hijos que formen parte de la familia numerosa que exceda del número mínimo" -- text 600 x 100 = 60000. Reviewed. -/
theorem anchor_ESTax_famNumHijoExtra : ESTax.famNumHijoExtra = 60000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 12401), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 1 (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "0 0 13.362,22 8,50 13.362,22 1.135,79 5.642,41 10,70 19.004,63 1.739,53 16.421,05 12,80 35.425,68 3.841,42 21.894,72 17,40 57.320,40 7.651,10 en adelante 20,50". Reviewed. -/
theorem anchor_ESTax_escalaMadrid : ESTax.escalaMadrid = [⟨0, 0, 850⟩, ⟨1336222, 113579, 1070⟩, ⟨1900463, 173953, 1280⟩, ⟨3542568, 384142, 1740⟩, ⟨5732040, 765110, 2050⟩] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 14890), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 2 a) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "a) El mínimo del contribuyente será, con carácter general, de 5.956,65 euros anuales. b) Cuando el contribuyente tenga una edad superior a 65 años, el mínimo se aumentará en 1.234,26 euros anuales. Si la edad es superior a 75 años, el mínimo se aumentará adicionalmente en 1.502,58 euros anuales." -- text 5956.65 x 100 = 595665. Reviewed. -/
theorem anchor_ESTax_minContribuyenteMad : ESTax.minContribuyenteMad = 595665 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 14890), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 2 b) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "a) El mínimo del contribuyente será, con carácter general, de 5.956,65 euros anuales. b) Cuando el contribuyente tenga una edad superior a 65 años, el mínimo se aumentará en 1.234,26 euros anuales. Si la edad es superior a 75 años, el mínimo se aumentará adicionalmente en 1.502,58 euros anuales." -- text 1234.26 x 100 = 123426. Reviewed. -/
theorem anchor_ESTax_minMas65Mad : ESTax.minMas65Mad = 123426 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 14890), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 2 b) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "a) El mínimo del contribuyente será, con carácter general, de 5.956,65 euros anuales. b) Cuando el contribuyente tenga una edad superior a 65 años, el mínimo se aumentará en 1.234,26 euros anuales. Si la edad es superior a 75 años, el mínimo se aumentará adicionalmente en 1.502,58 euros anuales." -- text 1502.58 x 100 = 150258. Reviewed. -/
theorem anchor_ESTax_minMas75Mad : ESTax.minMas75Mad = 150258 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 16432), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 2 bis (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "a) 2.575,85 euros anuales por el primer descendiente que genere derecho a la aplicación del mínimo por descendientes. b) 2.897,83 euros anuales por el segundo. c) 4.400 euros anuales por el tercero. d) 4.950 euros anuales por el cuarto y siguientes. Cuando el descendiente sea menor de tres años, la cuantía que corresponda al mínimo por descendientes, de las indicadas en este artículo, se aumentará". Reviewed. -/
theorem anchor_ESTax_minDescMad : ESTax.minDescMad = [257585, 289783, 440000, 495000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 16432), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 2 bis (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "a) 2.575,85 euros anuales por el primer descendiente que genere derecho a la aplicación del mínimo por descendientes. b) 2.897,83 euros anuales por el segundo. c) 4.400 euros anuales por el tercero. d) 4.950 euros anuales por el cuarto y siguientes. Cuando el descendiente sea menor de tres años, la cuantía que corresponda al mínimo por descendientes, de las indicadas en este artículo, se aumentará" -- text 3005.16 x 100 = 300516. Reviewed. -/
theorem anchor_ESTax_minDescMenor3Mad : ESTax.minDescMenor3Mad = 300516 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 25432), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 4.1 (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "Los contribuyentes podrán deducir 721,70 euros por cada hijo nacido o adoptado" -- text 721.70 x 100 = 72170. Reviewed. -/
theorem anchor_ESTax_madNacimiento : ESTax.madNacimiento = 72170 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 84992), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 18.1 (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "no sea superior a 30.930 euros en tributación individual o a 37.322,20 euros en tributación conjunta" -- text 30930 x 100 = 3093000. Reviewed. -/
theorem anchor_ESTax_madLimInd : ESTax.madLimInd = 3093000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 84992), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 18.1 (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "no sea superior a 30.930 euros en tributación individual o a 37.322,20 euros en tributación conjunta" -- text 37322.20 x 100 = 3732220. Reviewed. -/
theorem anchor_ESTax_madLimConj : ESTax.madLimConj = 3732220 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 85264), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 18.1 (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "cuando la suma de las bases imponibles de todos los miembros de la unidad familiar de la que el contribuyente pueda formar parte sea superior a 61.860 euros" -- text 61860 x 100 = 6186000. Reviewed. -/
theorem anchor_ESTax_madLimUnidad : ESTax.madLimUnidad = 6186000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 69485), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 14 (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "cuya suma de bases imponibles no sea superior a 24.744 euros podrán aplicar una deducción del 10 por 100" -- text 24744 x 100 = 2474400. Reviewed. -/
theorem anchor_ESTax_madFam2Lim : ESTax.madFam2Lim = 2474400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/madrid_dleg1_2010_20261211.txt (sha256 e03fa349e4b6fc7d, offset 69485), in force: DLeg 1/2010 Comunidad de Madrid, BOE texto consolidado (última actualización 10/07/2026; Ley 13/2023 versions, from 2023), art. 14 (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "cuya suma de bases imponibles no sea superior a 24.744 euros podrán aplicar una deducción del 10 por 100". Reviewed. -/
theorem anchor_ESTax_madFam2Pct : ESTax.madFam2Pct = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley49_2002_boe_20261211.txt (sha256 77a12f9caca0bdf4, offset 60892), in force: Ley 49/2002 art. 19.1, BOE texto consolidado (última actualización 20/12/2023; RDL 6/2023 version, from 1.1.2024) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "250 euros. 80 Resto base de deducción. 40" -- text 250 x 100 = 25000. Reviewed. -/
theorem anchor_ESTax_donTramo : ESTax.donTramo = 25000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley49_2002_boe_20261211.txt (sha256 77a12f9caca0bdf4, offset 60892), in force: Ley 49/2002 art. 19.1, BOE texto consolidado (última actualización 20/12/2023; RDL 6/2023 version, from 1.1.2024) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "250 euros. 80 Resto base de deducción. 40" -- text 80 x 100 = 8000. Reviewed. -/
theorem anchor_ESTax_donR1 : ESTax.donR1 = 8000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ley49_2002_boe_20261211.txt (sha256 77a12f9caca0bdf4, offset 60892), in force: Ley 49/2002 art. 19.1, BOE texto consolidado (última actualización 20/12/2023; RDL 6/2023 version, from 1.1.2024) (2025 model, vendored ESTax 1.x: provision unchanged in 2025 and 2026): "250 euros. 80 Resto base de deducción. 40" -- text 40 x 100 = 4000. Reviewed. -/
theorem anchor_ESTax_donR2 : ESTax.donR2 = 4000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pjc297_2026_boe_20261211.txt (sha256 88d1d9edde6dff15, offset 15105), in force: Orden PJC/297/2026 (BOE-A-2026-7296), cotización 2026, from 1.1.2026, art. 4 a) (rate unchanged from Orden PJC/178/2025): "el 28,30 por ciento, del que el 23,60 por ciento será a cargo de la empresa y el 4,70 por ciento, a cargo de la persona trabajadora" -- text 4.70 x 100 = 470. Reviewed. -/
theorem anchor_ESTax_ssCC : ESTax.ssCC = 470 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pjc297_2026_boe_20261211.txt (sha256 88d1d9edde6dff15, offset 103996), in force: Orden PJC/297/2026 (BOE-A-2026-7296), cotización 2026, from 1.1.2026, art. 33.2 a) 1.º (contratación indefinida) (unchanged from 2025): "7,05 por ciento, del que el 5,5 por ciento será a cargo de la empresa y el 1,55 por ciento, a cargo de la persona trabajadora" -- text 1.55 x 100 = 155. Reviewed. -/
theorem anchor_ESTax_ssDesempleo : ESTax.ssDesempleo = 155 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pjc297_2026_boe_20261211.txt (sha256 88d1d9edde6dff15, offset 107432), in force: Orden PJC/297/2026 (BOE-A-2026-7296), cotización 2026, from 1.1.2026, art. 33.2 c) (unchanged from 2025): "c) Formación profesional: el 0,70 por ciento, del que el 0,60 por ciento será a cargo de la empresa y el 0,10 por ciento, a cargo de la persona trabajadora". Reviewed. -/
theorem anchor_ESTax_ssFP : ESTax.ssFP = 10 := by decide
