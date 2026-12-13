import MzGlobal.Consumption
import MzGlobal.Property
import MzGlobal.Social
import MzGlobal.X4Property4
import MzGlobal.Y2026.Withholding

/-!
# MzGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mz_lei19-2017_cirps_arts54-56-57-60_ocr.txt (sha256 1f5ac58e41e24b2c, offset 1849), in force: CIRPS (Lei 33/2007 republished by Lei 19/2017, BR I Série n.º 202, 28.12.2017, official scan OCR); Lei 11/2025 (BR 248, from 1.1.2026) does not amend art. 57 n.2 a) and n.3 a), so in force 2026: share income 20 %%, term-deposit interest 10 %%, year 2026. Fixtures: interest 1,000,000 -> 100,000; dividends 1,000,000 -> 200,000: "São tributados à taxa de 20%: a) os rendimentos de acções, nominativas ou ao portador; b) os rendimentos do trabalho dependente e os rendimentos previstos na alínea b) do n.º 2 do artigo 8 e nas alí- neas d), e) e g) do n.º 3 do mesmo artigo, auferidos por não residentes em Moçambique; c) os lucros colocados à disposição dos respectivos associados ou titulares, incluindo os adiantamentos por conta". Reviewed. -/
theorem anchor_MzGlobal_otherTax26_o4 : MzGlobal.Y2026.Withholding.otherTax26 { id := "m", year := 2026, interest := 1000000 } 0 = 100000 ∧ MzGlobal.Y2026.Withholding.otherTax26 { id := "m", year := 2026, dividends := 1000000 } 0 = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mz_sisa_d46_2004_codigo-sisa.txt (sha256 0e73d87c236c6805, offset 17666), in force: Código da Sisa (Decreto 46/2004) art. 10 n.1 «A taxa da Sisa é de 2%», held 2004 edition (later amendments not checked). Fixture: home price 1,000,000 x 2% = 20,000: "A taxa da Sisa é de 2%". Reviewed. -/
theorem anchor_MzGlobal_sisa_o4 : ((MzGlobal.sisa.run [] MzGlobal.sisaT []).map (·.due)) = [20000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mz_inss_taxa-contributiva-tco.txt (sha256 701d8602057571e1, offset 2370), in force: INSS Moçambique official page 'Taxa contributiva TCO' (fetched 13.12.2026): employer 4 %. Fixture: payroll 1,000,000 x 4% = 40,000: "3% valor, taxa que juntamente com os 4% comparticipados pela entidade empregador perfazem 7%". Reviewed. -/
theorem anchor_MzGlobal_inss_o4 : ((MzGlobal.inss.run [] MzGlobal.inssT []).map (·.due)) = [40000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mz_sisa_d46_2004_codigo-sisa.txt (sha256 0e73d87c236c6805, offset 17666), in force: Código da Sisa (Decreto 46/2004) art. 10 n.1 2 %% and n.2 10 %% where the acquirer resides in a clearly more favourable tax territory; held 2004 edition. Model: rate 1/50 = 2 %%, 1/10 = 10 %%: "A taxa da Sisa é de 2% e aplica-se sobre o valor determinado nos termos do Capítulo III 2. Nos casos em que o adquirente ou os sócios do adquirente tenham a residência em território sujeito a um regime fiscal claramente mais favorável, tal como definido no Código do IRPC, a taxa é sempre de 10%". Reviewed. -/
theorem anchor_MzGlobal_transfers26_o4 : (MzGlobal.X4Property4.transfers26.map (fun t => (t.rate.bands.map (·.rateNum), t.rate.rateDen))) = [([1], 50), ([1], 10)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mz_br248-sup_2025-12-29_lei11-2025_irps_20261127.txt (sha256 b35ff60a61277e6e, offset 46502), in force: Lei n.º 11/2025 de 29 de Dezembro (altera o CIRPS, em vigor a 1.1.2026), Boletim da República I Série n.º 248, suplemento, art. 65-A n.º 1 table (centavos; coefficient in bp), parsed row by row from the pdftotext -layout text by a parser (BR PDF from exchange/law/MZ, copied by A25 + ARCHIVE_INDEX): "Artigo 65-A noutros estabelecidos na lei a entidade devedora dos rendimentos sujeitos a retenção na fonte é obrigada, na (Retenção na fonte do imposto relativo aos rendimentos data do reconhecimento do custo, no acto do pagamento, do trabalho dependente) do vencimento, ainda que presumido, da sua colocação à disposição, da sua liquidação ou do apuramento do 1. As entidades devedoras de rendimento ". Reviewed. -/
theorem anchor_MzGlobal_Y2026_Withholding_table26_a25 : (MzGlobal.Y2026.Withholding.table26.map (fun r => (r.lo, r.vals, r.coef))) = ([(2025000, [some 0, none, none, none, none], 1000), (2075000, [some 5000, some 0, none, none, none], 1000), (2100000, [some 7500, some 2500, some 0, none, none], 1000), (2125000, [some 10000, some 5000, some 2500, some 0, none], 1000), (2175000, [some 15000, some 10000, some 7500, some 5000, some 0], 1000), (2225000, [some 20000, some 15000, some 12500, some 10000, some 5000], 1500), (3275000, [some 177500, some 172500, some 170000, some 167500, some 162500], 2000), (6075000, [some 737500, some 732500, some 730000, some 727500, some 722500], 2500), (14475000, [some 2837500, some 2832500, some 2830000, some 2827500, some 2822500], 3200)] : List (Int × List (Option Int) × Int)) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mz_br250_2022-12-28_lei22-2022_civa_20261127.txt (sha256 d42e747d940cdc25, offset 7108), in force: Lei n.º 22/2022 de 28 de Dezembro (BR I Série n.º 250), CIVA art. 17 n.º 1: «A taxa do imposto é de 16%» (at.gov.mz PDF, copied by A25 from exchange/law/MZ + ARCHIVE_INDEX); Lei n.º 10/2025 (BR 248, from 1.1.2026) amends the CIVA but not art. 17 (no art. 17 in its text); the art. 17-A 5 % reduced rate is not modelled (reduced := 0): "Artigo 17 (Taxa do imposto) 1. A taxa do imposto é de 16%.". Reviewed. -/
theorem anchor_MzGlobal_vatX_a25 : MzGlobal.vatX.standard = 16 * 100 := by decide
