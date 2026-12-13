import MzTax.Basic

/-!
# MzTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mz_inss_taxa-contributiva-tco.txt (sha256 701d8602057571e1, offset 2370), in force: INSS Moçambique official page 'Taxa contributiva TCO' (fetched 13.12.2026): worker 3 %, employer 4 %, total 7 %; the joint ministerial diploma fixing the rate is not held: "3% valor, taxa que juntamente com os 4% comparticipados pela entidade empregador perfazem 7%". Reviewed. -/
theorem anchor_MzTax_inssWorkerBp_o4 : MzTax.inssWorkerBp = 3 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mz_lei19-2017_cirps_arts54-56-57-60_ocr.txt (sha256 1f5ac58e41e24b2c, offset 207), in force: CIRPS (Lei 33/2007 republished by Lei 19/2017, BR I Série n.º 202, 28.12.2017, official scan OCR); Lei 11/2025 (BR 248, from 1.1.2026) does not amend art. 54, so in force 2026: 10 %% to 42,000; 15 %% less 2,100; 20 %% less 10,500; 25 %% less 35,700; 32 %% less 141,540. Fixtures: 42000x10%%=4200; 168000x15%%-2100=23100; 504000x20%%-10500=90300; 1512000x25%%-35700=342300; 2000000x32%%-141540=498460: "Até 42.000 | 10% | — | | De 42.001 a 168.000 | 15% | 2.100 | | De 168.001 a 504.000 | 20% | 10.500 | | De 504.001 a 1.512.000 | 25% | 35.700 | | Além de 1.512.000 | 32% | 141.540 |". Reviewed. -/
theorem anchor_MzTax_scale54_o4 : MzTax.scale54 42000 = 4200 ∧ MzTax.scale54 168000 = 23100 ∧ MzTax.scale54 504000 = 90300 ∧ MzTax.scale54 1512000 = 342300 ∧ MzTax.scale54 2000000 = 498460 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mz_lei19-2017_cirps_arts54-56-57-60_ocr.txt (sha256 1f5ac58e41e24b2c, offset 4569), in force: CIRPS (Lei 33/2007 republished by Lei 19/2017, BR I Série n.º 202, 28.12.2017, official scan OCR); Lei 11/2025 (BR 248, from 1.1.2026) does not amend art. 60, so in force 2026: n.1 b) 600 / 900 / 1,200 / 1,800 MT for 1 / 2 / 3 / 4+ dependants: "1.800,00MT por cada sujeito passivo; b) 600,00MT quando existe um dependente; 900,00MT quando existam dois dependentes; 1.200,00MT quando existam três dependentes e 1.800,00MT quando existam quatro ou mais dependentes". Reviewed. -/
theorem anchor_MzTax_depCredit_o4 : MzTax.depCredit 0 = 0 ∧ MzTax.depCredit 1 = 600 ∧ MzTax.depCredit 2 = 900 ∧ MzTax.depCredit 3 = 1200 ∧ MzTax.depCredit 4 = 1800 ∧ MzTax.depCredit 5 = 1800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mz_lei19-2017_cirps_arts54-56-57-60_ocr.txt (sha256 1f5ac58e41e24b2c, offset 1339), in force: CIRPS (Lei 33/2007 republished by Lei 19/2017, BR I Série n.º 202, 28.12.2017, official scan OCR); Lei 11/2025 (BR 248, from 1.1.2026) does not amend art. 56 and 60, so in force 2026: art. 56 n.1 «Não é tributado o rendimento colectável anual inferior ou igual a 225.000,00MT, ficando o excedente sujeito a imposto»; art. 60 n.1 a) 1,800 MT per taxpayer. Fixtures: base 1,000,000 -> excess 775,000 x 25%% = 193,750 - 35,700 = 158,050 - 1,800 = 156,250; base 225,000 -> 0; 225,001 -> max(0, 0 - 1,800) = 0: "225.000, 00MT, ficando o excedente sujeito a imposto". Reviewed. -/
theorem anchor_MzTax_annualTax_o4 : MzTax.annualTax 1000000 0 = 156250 ∧ MzTax.annualTax 225000 0 = 0 ∧ MzTax.annualTax 225001 0 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mz_lei19-2017_cirps_arts54-56-57-60_ocr.txt (sha256 1f5ac58e41e24b2c, offset 1849), in force: CIRPS (Lei 33/2007 republished by Lei 19/2017, BR I Série n.º 202, 28.12.2017, official scan OCR); Lei 11/2025 (BR 248, from 1.1.2026) does not amend art. 57 n.2 a) and n.3 a), so in force 2026 (Lei 11/2025 only adds n.3 e), f) and n.5): share income 20 %%, term-deposit interest 10 %%. Fixtures (no adults): interest 1,000,000 x 10%% = 100,000; dividends 1,000,000 x 20%% = 200,000: "São tributados à taxa de 20%: a) os rendimentos de acções, nominativas ou ao portador; b) os rendimentos do trabalho dependente e os rendimentos previstos na alínea b) do n.º 2 do artigo 8 e nas alí- neas d), e) e g) do n.º 3 do mesmo artigo, auferidos por não residentes em Moçambique; c) os lucros colocados à disposição dos respectivos associados ou titulares, incluindo os adiantamentos por conta". Reviewed. -/
theorem anchor_MzTax_otherTaxAt_o4 : MzTax.otherTaxAt { id := "m", year := 2026, interest := 1000000 } 0 = 100000 ∧ MzTax.otherTaxAt { id := "m", year := 2026, dividends := 1000000 } 0 = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mz_br248-sup_2025-12-29_lei11-2025_irps_20261127.txt (sha256 b35ff60a61277e6e, offset 47941), in force: Lei 11/2025 (BR I Série n.º 248, in force 1.1.2026) CIRPS art. 65-A n.1 table: coefficients 0,10 from 20.250; 0,15 from 22.250; 0,20 from 32.750; 0,25 from 60.750; 0,32 from 144.750 (meticais/month; rate bp): "De 20.250,00 até 20.749,99 0,00 - - - - 0,10 De 20.750,00 até 20.999,99 50,00 0,00 - - - 0,10 De 21.000,00 até 21.249,99 75,00 25,00 0,00 - - 0,10 De 21.250,00 até 21.749,99 100,00 50,00 25,00 0,00 - 0,10 De 21.750,00 até 22.249,99 150,00 100,00 75,00 50,00 0,00 0,10 De 22.250,00 até 32.749,99 200,00 150,00 125,00 100,00 50,00 0,15 De 32.750,00 até 60.749,99 1.775,00 1.725,00 1.700,00 1.675,00 1.6". Reviewed. -/
theorem anchor_MzTax_sched_o4 : MzTax.sched = TaxKernel.Schedule.ofList [(0, 0), (20250, 10 * 100), (22250, 15 * 100), (32750, 20 * 100), (60750, 25 * 100), (144750, 32 * 100)] := by decide
