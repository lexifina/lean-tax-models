import PTTax.Household
import PTTax.Params
import PTTax.Years

/-!
# PTTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs78a_portal_20261211.txt (sha256 fd0f693168eb12df, offset 802), in force: CIRS art. 78.º-A n.º 1 a), Portal das Finanças codigo actualizado fetched 2026-12-11: "a) Por cada dependente o montante fixo de € 600". Reviewed. -/
theorem anchor_PTTax_dedDependent : PTTax.dedDependent = 600 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs78a_portal_20261211.txt (sha256 fd0f693168eb12df, offset 1597), in force: CIRS art. 78.º-A n.º 2 a), Portal das Finanças fetched 2026-12-11: "2 - Às deduções previstas no número anterior somam-se os seguintes montantes: a) € 126 por cada dependente referido na alínea a) e € 63 a cada sujeito passivo referido na alínea b) do número anterior quando o dependente não ultrapasse três anos de idade". Reviewed. -/
theorem anchor_PTTax_dedUnder3 : PTTax.dedUnder3 = 126 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs78a_portal_20261211.txt (sha256 fd0f693168eb12df, offset 2115), in force: CIRS art. 78.º-A n.º 3 (Lei 24-D/2022), Portal das Finanças fetched 2026-12-11: "3 - Quando exista mais de um dependente, à dedução prevista nas alíneas a) e b) do n.º 1 somam-se os montantes de € 300 e € 150, respetivamente, para o segundo dependente e seguintes que não ultrapassem seis anos de idade". Reviewed. -/
theorem anchor_PTTax_dedSecondUnder6 : PTTax.dedSecondUnder6 = 300 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/portaria_6B_2025_1_dr.txt (sha256 3e3d2b915e92273d, offset 2354), in force: Portaria n.º 6-B/2025/1 (DR 6.1.2025): IAS 2025: "O valor do IAS para o ano de 2025 é de € 522,50.". Reviewed. -/
theorem anchor_PTTax_ias_2025 : PTTax.ias = 52250 ∧ PTTax.y2025.ias = 52250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs12b_portal_20261211.txt (sha256 988592bd0e7ca5b3, offset 714), in force: CIRS art. 12.º-B n.º 1 and 5 in the wording of Lei n.º 45-A/2024 (OE 2025, in force 1.1.2025; no later change shown by the AT portal text of 11.12.2026): "1 - Os rendimentos das categorias A e B, auferidos por sujeito passivo que tenha até 35 anos de idade, que não seja considerado dependente, ficam parcialmente isentos do IRS, nos 10 primeiros anos de obtenção de rendimentos, mediante opção na declaração de rendimentos a que se refere o artigo 57.º. (Redação da Lei n.º 45-A/2024, de 31 de dezembro) 2 - (Revogado.) (Redação da Lei n.º 45-A/2024, de ". Reviewed. -/
theorem anchor_PTTax_jovem_2025 : PTTax.jovemMaxAge = 35 ∧ PTTax.jovemPct 1 = 100 ∧ PTTax.jovemPct 2 = 75 ∧ PTTax.jovemPct 4 = 75 ∧ PTTax.jovemPct 5 = 50 ∧ PTTax.jovemPct 7 = 50 ∧ PTTax.jovemPct 8 = 25 ∧ PTTax.jovemPct 10 = 25 ∧ PTTax.jovemPct 11 = 0 ∧ PTTax.jovemCap = 55 * 52250 ∧ PTTax.y2025.jovem = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/portaria_112_2025_1_dr.txt (sha256 dd961aa0701909ef, offset 3092), in force: Portaria n.º 112/2025/1 art. 2 n.º 1 (monthly abono de família 2025 by escalão and age band; effects from 1.1.2025): "1 — Os montantes mensais do abono de família para crianças e jovens, previsto na alínea a) do artigo 3.º do Decreto-Lei n.º 176/2003, de 2 de agosto, são os seguintes: a) Em relação ao 1.º escalão de rendimentos: i) € 186,87, para crianças com idade igual ou inferior a 36 meses; 1/3 1.ª série Portaria n.º 112/2025/1 N.º 52 14-03-2025 ii) € 73,51, para crianças e jovens com idade superior a 36 mese". Reviewed. -/
theorem anchor_PTTax_abonoMonthly_2025 : PTTax.y2025.abonoM = [(18687, 7351, 7351), (15817, 7351, 7351), (12923, 5805, 5318), (8653, 4381, 0)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/portaria_112_2025_1_dr.txt (sha256 dd961aa0701909ef, offset 6167), in force: Portaria n.º 112/2025/1 art. 4 (monoparental majoração 50 %): "monoparentalidade corresponde à aplicação de 50 %". Reviewed. -/
theorem anchor_PTTax_abonoMono_2025 : PTTax.y2025.abonoMonoFirstBps = 50 * 100 ∧ PTTax.y2025.abonoMonoOtherBps = 50 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl176_2003_art014_v20230101_portugal-law_704c2ca50a2f.md (sha256 7517973660e84ee1, offset 621), in force: DL 176/2003 art. 14 n.º 2 (wording of Lei 24-D/2022, in force 2023-01-01, unchanged in 2025): escalão limits 0,5 / 1 / 1,7 / 2,5 x IAS; in tenths 5 / 10 / 17 / 25: "1.º escalão - rendimentos iguais ou inferiores a 0,5; 2.º escalão - rendimentos superiores a 0,5 e iguais ou inferiores a 1; 3.º escalão - rendimentos superiores a 1 e iguais ou inferiores a 1,7; 4.º escalão - rendimentos superiores a 1,7 e iguais ou inferiores a 2,5; 5.º escalão - rendimentos superiores a 2,5.". Reviewed. -/
theorem anchor_PTTax_abonoLimitsTenths_2025 : PTTax.abonoLimitsTenths = [5, 10, 17, 25] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl176_2003_art014_v20230101_portugal-law_704c2ca50a2f.md (sha256 7517973660e84ee1, offset 938), in force: DL 176/2003 art. 14 n.º 2-3 (in force 2023-01-01, unchanged in 2025): the limits are applied to 14 x IAS; with IAS 2025 522,50 EUR (anchor_PTTax_ias_2025): 14 x 522,50 = 7 315 EUR, limits 3 657,50 / 7 315 / 12 435,50 / 18 287,50 EUR of reference income, a limit itself in the lower escalão (iguais ou inferiores): "O valor anual dos rendimentos a considerar para efeitos do número anterior corresponde a 14 vezes o valor do IAS.". Reviewed. -/
theorem anchor_PTTax_abonoEscalao_2025 : PTTax.abonoEscalao 365750 1 = 1 ∧ PTTax.abonoEscalao 365751 1 = 2 ∧ PTTax.abonoEscalao 731500 1 = 2 ∧ PTTax.abonoEscalao 731501 1 = 3 ∧ PTTax.abonoEscalao 1243550 1 = 3 ∧ PTTax.abonoEscalao 1243551 1 = 4 ∧ PTTax.abonoEscalao 1828750 1 = 4 ∧ PTTax.abonoEscalao 1828751 1 = 5 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl176_2003_art009_v20100801_portugal-law_49b9e808f1b9.md (sha256 7d587eec1c3c1887, offset 311), in force: DL 176/2003 art. 9 n.º 1 a) (wording of DL 70/2010, unchanged in 2025): household income divided by the titulares + 1; two titulares: 3 x 1,7 x 14 x 522,50 EUR = 37 306,50 EUR is the last income in the 3.º escalão; one titular: 2 x 12 435,50 = 24 871 EUR: "No caso do abono de família para crianças e jovens, pelo número de titulares de direito ao abono, inseridos no agregado familiar, acrescido de um;". Reviewed. -/
theorem anchor_PTTax_abono_divisor_2025 : (PTTax.abono 3730650 [8, 10] false).2 = 3 ∧ (PTTax.abono 3730651 [8, 10] false).2 = 4 ∧ (PTTax.abono 2487100 [8] false).2 = 3 ∧ (PTTax.abono 2487101 [8] false).2 = 4 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs68ra_202512_exch_20261127.txt (sha256 4f11ead10eccd830, offset 785), in force: CIRS art. 68.º n.º 1, redação Lei n.º 55-A/2025 (em vigor até dezembro de 2025; tax year 2025), AT Portal ra/irs68ra_202512: "Até 8 059 | 12,50 | 12,500 |" (column A 12,50 % in pcm (x1000)). Reviewed. -/
theorem anchor_PTTax_art68FirstRate_2025 : PTTax.art68FirstRate = 12500 ∧ PTTax.lim1 = 8059 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs78b_portal_20261213.txt (sha256 e4e31611d9546b08, offset 439), in force: CIRS art. 78.º-B n.º 1, redação DL 28/2019 (in force 2025 and 2026), AT Portal fetched 2026-12-13: "35 % do valor suportado por qualquer membro do agregado familiar, com o limite global de € 250". Reviewed. -/
theorem anchor_PTTax_despGeraisRate_2025 : PTTax.despGeraisRate = 35 ∧ PTTax.limDespesasGerais = 250 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs78b_portal_20261213.txt (sha256 e4e31611d9546b08, offset 2990), in force: CIRS art. 78.º-B n.º 9 (aditado Lei 82-E/2014; unchanged by DL 49/2025), AT Portal fetched 2026-12-13: "é de 45 % do valor suportado por qualquer membro do agregado familiar, com o limite global de (euro) 335". Reviewed. -/
theorem anchor_PTTax_despGeraisRateMono_2025 : PTTax.despGeraisRateMono = 45 ∧ PTTax.despGeraisCapMono = 335 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs31_exch_20261127.txt (sha256 a76957a53f3d619a, offset 1206), in force: CIRS art. 31.º n.º 1 b) (wording in force since Lei 24-D/2022 for n.º 1 a); b) unchanged; AT Portal fetched 2026-11-27): "b) 0,75 aos rendimentos das atividades profissionais especificamente previstas na tabela a que se refere o artigo 151.º" (coefficient 0,75 in per cent). Reviewed. -/
theorem anchor_PTTax_coefProfessional_2025 : PTTax.coefProfessional = 75 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs40a_exch_20261127.txt (sha256 bfa411a5a54f2152, offset 738), in force: CIRS art. 40.º-A n.º 1, AT Portal fetched 2026-11-27 (no amendment listed for 2025/2026): "considerados em apenas 50 % do seu valor". Reviewed. -/
theorem anchor_PTTax_dividendEnglobPct_2025 : PTTax.dividendEnglobPct = 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs71_portal_20261211.txt (sha256 d407be43413ef3b8, offset 677), in force: CIRS art. 71.º n.º 1 a), AT Portal fetched 2026-12-11: "à taxa liberatória de 28 %: a) Os rendimentos de capitais obtidos em território português". Reviewed. -/
theorem anchor_PTTax_rateLiberatoria_2025 : PTTax.rateLiberatoria = 28 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs72_portal_20261211.txt (sha256 ef2a00c1f62492b6, offset 632), in force: CIRS art. 72.º n.º 1 c) (redação Lei 24-D/2022, in force 2025), AT Portal fetched 2026-12-11: "1 - São tributados à taxa autónoma de 28 %". Reviewed. -/
theorem anchor_PTTax_rateGains_2025 : PTTax.rateGains = 28 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs72_portal_20261211.txt (sha256 ef2a00c1f62492b6, offset 1704), in force: CIRS art. 72.º n.º 2 (redação Lei 56/2023, in force 2025), AT Portal fetched 2026-12-11: "arrendamento habitacional, incluindo os referidos na alínea b) do n.º 5 do artigo 8.º, são tributados à taxa autónoma de 25 %". Reviewed. -/
theorem anchor_PTTax_rateRentHousing_2025 : PTTax.rateRentHousing = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/crc_art053_gl_20261212.md (sha256 4fe52baf77a0f841, offset 164), in force: Código dos Regimes Contributivos art. 53.º (consolidated, portugal-law mirror of the official DRE text): "cabendo 23,75 % à entidade empregadora e 11 % ao trabalhador". Reviewed. -/
theorem anchor_PTTax_tsuEmployee_2025 : PTTax.tsuEmployee = 11 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/crc_art168_gl_20261212.md (sha256 8f01277e3db76b99, offset 112), in force: Código dos Regimes Contributivos art. 168.º n.º 1 (consolidated, portugal-law mirror): "trabalhadores independentes é fixada em 21,4 %" (21,4 % in bp). Reviewed. -/
theorem anchor_PTTax_tsuIndependent_2025 : PTTax.tsuIndependent = 2140 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/crc_art162_gl_20261212.md (sha256 2911aea543d04ae4, offset 302), in force: Código dos Regimes Contributivos art. 162.º n.º 1 a) (consolidated, portugal-law mirror): "a) 70 % do valor total de prestação de serviços". Reviewed. -/
theorem anchor_PTTax_independentBasePct_2025 : PTTax.independentBasePct = 70 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/portaria_112_2025_1_dr.txt (sha256 dd961aa0701909ef, offset 6167), in force: Portaria n.º 112/2025/1 art. 4 (2025 monoparental majoração, per cent): "monoparentalidade corresponde à aplicação de 50 %". Reviewed. -/
theorem anchor_PTTax_abonoMonoPct_2025 : PTTax.abonoMonoPct = 50 := by decide
