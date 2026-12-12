import ClGlobal.Y2026.Capital
import ClGlobal.Y2026.Pit.Params
import ClGlobal.Y2026.Transfers

/-!
# ClGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_6368_v20261211_20261211.txt (sha256 a1e6ae07f2a9958e, offset 441613), in force: DL 824 Ley sobre Impuesto a la Renta, current version from LeyChile (BCN, get_norma_json idNorma=6368, fetched 11 Dec 2026), in force 2026; art. 52 as amended by Ley 21.210 (D.O. 24.02.2020: 35 % to 310 UTA, 40 % above); the LeyChile text interleaves amendment notes: "tas que no excedan de 13,5 unidades tributarias anuales, estarán exentas de este impuesto; Sobre la parte que exceda de 13,5 y no sobrepase las 30 unidades tributarias anuales, 4%; Sobre la parte que exceda de 30 y no sobrepase las 50 unidades tributarias anuales, 8%; Sobre la parte que exceda de 50 y no sobrepase las 70 unidades tributarias anuales, 13,5%; Sobre la parte que exceda de 70 y no sob". Reviewed. -/
theorem anchor_ClTax26_scaleTenths : ClTax26.scaleTenths = [(0, 0), (135, 400), (300, 800), (500, 1350), (700, 2300), (900, 3040), (1200, 3500), (3100, 4000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_6368_v20261211_20261211.txt (sha256 a1e6ae07f2a9958e, offset 439309), in force: DL 824 Ley sobre Impuesto a la Renta, current version from LeyChile (BCN, get_norma_json idNorma=6368, fetched 11 Dec 2026), in force 2026; art. 50: "un 30% de los ingresos brutos anuales" -- text 30 x 100 = 3000. Reviewed. -/
theorem anchor_ClTax26_presumedRate : ClTax26.presumedRate = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_6368_v20261211_20261211.txt (sha256 a1e6ae07f2a9958e, offset 439541), in force: DL 824 Ley sobre Impuesto a la Renta, current version from LeyChile (BCN, get_norma_json idNorma=6368, fetched 11 Dec 2026), in force 2026; art. 50: "En ningún caso dicha rebaja podrá exceder de la cantidad de 15 unidades tributarias anuales" -- text 15 x 1 = 15. Reviewed. -/
theorem anchor_ClTax26_presumedCapUTA : ClTax26.presumedCapUTA = 15 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_6368_v20261211_20261211.txt (sha256 a1e6ae07f2a9958e, offset 470812), in force: DL 824 Ley sobre Impuesto a la Renta, current version from LeyChile (BCN, get_norma_json idNorma=6368, fetched 11 Dec 2026), in force 2026; art. 57: "no exceda en conjunto de veinteLEY 18682 Art. 1º Nº 8 a) D.O. 31.12.1987 unidades tributarias mensuales vigentes en el mes de diciembre de cada año". Reviewed. -/
theorem anchor_ClTax26_interestExemptUTM : ClTax26.interestExemptUTM = 20 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl3500_7147_v20261211_20261211.txt (sha256 5cfc026bec45af96, offset 390519), in force: DL 3.500, current version from LeyChile (BCN, idNorma=7147, fetched 11 Dec 2026), in force 2026; art. 85: "estarán afectas a una cotización uniforme del siete por ciento en la parte que no exceda de sesenta Unidades de Fomento del día de su pago". Reviewed. -/
theorem anchor_ClTax26_ratePensionHealth : ClTax26.ratePensionHealth = 700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl3500_7147_v20261211_20261211.txt (sha256 5cfc026bec45af96, offset 390519), in force: DL 3.500, current version from LeyChile (BCN, idNorma=7147, fetched 11 Dec 2026), in force 2026; art. 85 (60 UF, in tenths): "estarán afectas a una cotización uniforme del siete por ciento en la parte que no exceda de sesenta Unidades de Fomento del día de su pago". Reviewed. -/
theorem anchor_ClTax26_pensionCapUFTenths : ClTax26.pensionCapUFTenths = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/herencias_28367_v20261211_20261211.txt (sha256 b59c1bfad3795eb7, offset 1475), in force: Ley 16.271 art. 2, current LeyChile version (idNorma 28367, fetched 11 Dec 2026): "Las asignaciones que no excedan de ochenta unidades tributarias anuales pagarán un 1%; La cantidad que resulte del párrafo inmediatamente anterior sobre las asignaciones de ochenta unidades tributarias anuales, y por la parte que exceda de esta suma y no pase de ciento sesenta unidades tributarias anuales, 2,5%; La cantidad que resulte del párrafo inmediatamente anterior sobre las asignaciones de ". Reviewed. -/
theorem anchor_ClGlobal_Y2026_Transfers_scale26 : ClGlobal.Y2026.Transfers.scale26 100 = TaxKernel.Schedule.ofList [(0, 100), (80 * ClGlobal.Y2026.Transfers.uta26, 250), (160 * ClGlobal.Y2026.Transfers.uta26, 500), (320 * ClGlobal.Y2026.Transfers.uta26, 750), (480 * ClGlobal.Y2026.Transfers.uta26, 1000), (640 * ClGlobal.Y2026.Transfers.uta26, 1500), (800 * ClGlobal.Y2026.Transfers.uta26, 2000), (1200 * ClGlobal.Y2026.Transfers.uta26, 2500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_6368_v20261211_20261211.txt (sha256 a1e6ae07f2a9958e, offset 130064), in force: LIR art. 17 N° 8 b) ii) (LeyChile current), 8.000 UF: "la suma total equivalente a 8.000 unidades de fomento.". Reviewed. -/
theorem anchor_ClGlobal_Y2026_Capital_excess26 : ClGlobal.Y2026.Capital.excess26 (ClGlobal.Y2026.Capital.ufToPesos26 8000) = 0 ∧ ClGlobal.Y2026.Capital.excess26 (ClGlobal.Y2026.Capital.ufToPesos26 8000 + 1000) = 1000 := by decide
