import CnmoGlobal.Consumption
import CnmoGlobal.Property
import CnmoGlobal.Social
import CnmoGlobal.Y2026.Model

/-!
# CnmoGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mo_lei5_2024_mirror.md (sha256 c05928e5ca85f5b9, offset 1071), in force: 2024-04-20 (Lei n.º 5/2024 art. 2.º, Tabela Geral do Imposto do Selo art. 42; unchanged in 2026): "Transmissões de bens imóveis a título oneroso Até 2 000 000 patacas 1% Selo de verba No que exceder 2 000 000 patacas e até 4 000 000 patacas 2% Selo de verba No que exceder 4 000 000 patacas 3%". Reviewed. -/
-- provenance: statute (Lei n.º 5/2024 art. 2.º, Tabela Geral art. 42: 'Até 2 000 000 patacas 1%', 'No que exceder 2 000 000 patacas e até 4 000 000 patacas 2%', 'No que exceder 4 000 000 patacas 3%'; 2 000 000 x 1% = 20 000; + 2 000 000 x 2% = 60 000; + 1 000 000 x 3% = 90 000)
theorem anchor_cnmo_seloBands_o5 : CnmoGlobal.Y2026.moSeloBands 2000000 = 20000 ∧ CnmoGlobal.Y2026.moSeloBands 4000000 = 60000 ∧ CnmoGlobal.Y2026.moSeloBands 5000000 = 90000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mo_ra17_2026_mirror.md (sha256 a5e89732761b7bb7, offset 7958), in force: 2026-06-15 (Regulamento Administrativo n.º 17/2026 art. 6.º n.º 1; entry in force art. 17.º): "é de 10 000 patacas e de 6 000 patacas, respectivamente.". Reviewed. -/
-- provenance: statute (RA n.º 17/2026 art. 6.º n.º 1: montante 'é de 10 000 patacas e de 6 000 patacas, respectivamente' for permanent / non-permanent residents; one permanent resident adult -> 10 000)
theorem anchor_cnmo_wealthPartaking_o5 : (CnmoGlobal.Y2026.wealthPartaking26.amount { id := "h", household := { id := "h", adults := [{ age := 40 }] } }) = some 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mo_lei13_2025_orcamento2026_dsaj.html (sha256 8c3a7af3d255c2cb, offset 29118), in force: Lei n.º 13/2025 (Orçamento de 2026), DSAJ text: for 2026 a fixed deduction of MOP 3,500 from the contribuição predial urbana (individuals): "para o ano econmico de 2026, uma deduo colecta da contribuio predial urbana pelo valor fixo de $3 500,00 (trs mil e quinhentas patacas)". Reviewed. -/
theorem anchor_CnmoGlobal_Property_moReduction : CnmoGlobal.Property.moReduction { id := "h", household := { id := "h" } } = 3500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mo_lei2_78M_rip_dsaj_20261213.txt (sha256 ce5696b3383a4766, offset 15009), in force: Lei n.º 2/78/M (Regulamento do Imposto Profissional) art. 7.º n.º 1, consolidated DSAJ text (bo.dsaj.gov.mo/bo/i/78/08/lei02.asp, fetched 2026-12-13, last amended Lei 24/2024), bands in force 2026; 2026 exemption MOP 144 000 (198 000 over 65) and 30 % deduction from Lei n.º 13/2025 art. 18.º n.ºs 1, 2, 5 (law/mo_lei13_2025_orcamento2026_dsaj.html); 25 % fixed allowance art. 4.º al. o); rounding up art. 8.º n.º 2. Conditions: bands on taxable income over the exemption: modelled; 25 % allowance: modelled; over-65/invalidity higher limit: modelled for age only (invalidity not modelled); other art. 4 deductions: not modelled.: "No que exceder e progressivamente: Até 20 000,00 patacas 7% De 20 001,00 a 40 000,00 patacas 8% De 40 001,00 a 80 000,00 patacas 9% De 80 001,00 a 160 000,00 patacas 10% De 160 001,00 a 280 000,00 patacas 11% Acima de 280 000,00 patacas 12% 2.". Reviewed.C. -/
-- provenance: statute (Lei 2/78/M art. 7.º n.º 1 'Até 20 000,00 patacas 7%' ... 'Acima de 280 000,00 patacas 12%'; Lei 13/2025 art. 18.º n.º 2 limit 144 000; art. 4.º o) 25 %. Wage 1,234,567: 0.75 x 1,234,567 = 925,925.25; - 144,000 = 781,925.25; 20,000x7% 1,400 + 20,000x8% 1,600 + 40,000x9% 3,600 + 80,000x10% 8,000 + 120,000x11% 13,200 + 501,925.25x12% 60,231.03 = 88,031.03; x400 = 35,212,412; after 30 % deduction 61,621.72, rounded up 61,622)
theorem anchor_CnmoGlobal_ipTaxRaw400_o5c : CnmoGlobal.Social.ipTaxRaw400 144000 1234567 = 35212412 ∧ CnmoGlobal.Social.ipTaxFor false 1234567 = 61622 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mo_lei17_88M_selo_dsaj_20261213.txt (sha256 b6b4222af3f57d2a, offset 78859), in force: Tabela Geral do Imposto do Selo (Lei n.º 17/88/M) artigo 13, consolidated DSAJ text fetched 2026-12-13 (bo.dsaj.gov.mo/bo/i/88/26/lei17.asp), in force 2026: 5‰ « Selo de verba »; n.º 3 « O selo deste artigo é reduzido a metade quando tenha havido isenção do imposto do selo sobre transmissões de bens ». Conditions: sale by deed: modelled (every real-estate purchase); value per transfer-duty rules: modelled as max(price, assessed); halving on exemption: modelled (only when the whole art. 42 duty is exempt); fixed stamp of arts. 24/27: not modelled.: "13 Compra e venda ou cessão onerosa de bens móveis ou imóveis por auto ou termo judicial, por escritura pública ou por instrumento notarial ". Reviewed.C. -/
-- provenance: statute (Tabela Geral art. 13 '5‰', n.º 3 'reduzido a metade'; 7,654,321 x 5 / 1000 = 38,271.6 -> 38,271; halved 7,654,321 x 2.5 / 1000 = 19,135.8 -> 19,135)
theorem anchor_CnmoGlobal_moSeloEscritura_o5c : CnmoGlobal.Y2026.moSeloEscritura 7654321 false = 38271 ∧ CnmoGlobal.Y2026.moSeloEscritura 7654321 true = 19135 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mo_lei17_88M_selo_dsaj_20261213.txt (sha256 b6b4222af3f57d2a, offset 81669), in force: Tabela Geral do Imposto do Selo (Lei n.º 17/88/M) artigos 15 (5 % « Selo especial » on the tax), 42 (1/2/3 %, « Acresce o selo do artigo 15 ») and 13 (5‰ deed), consolidated DSAJ text fetched 2026-12-13; Lei n.º 13/2025 artigo 12 (2026 first-dwelling exemption up to MOP 6 000 000, residents of age who never used it). Conditions: onerous transfer of real estate: modelled; first-home exemption: input flags firstHome/nonResident, age of majority not modelled; co-acquirer split art. 12 n.º 4: not modelled.: "15 Conhecimento das contribuições e impostos, sobre o seu valor 5% Selo especial". Reviewed.C. -/
-- provenance: statute (art. 42: 2,000,000 x 1% 20,000 + 2,000,000 x 2% 40,000 + 3,654,321 x 3% 109,629.63 = 169,629.63 -> 169,629; art. 15: 5% = 8,481.45 -> 8,481; art. 13: 5‰ of 7,654,321 = 38,271.6 -> 38,271; total 216,381)
theorem anchor_CnmoGlobal_seloTransmissao26_o5c : (CnmoGlobal.Y2026.seloTransmissao26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 7654321 }] } []).map (·.due) = [169629 + 8481 + 38271] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mo_lei4_99M_dsaj_annotated_20261122.html (sha256 92f26a65a9a1f2ab, offset 64553), in force: Regulamento do Imposto de Consumo (Lei n.º 4/99/M), Tabela Grupo II as amended by Lei n.º 8/2008 and Grupo III as substituted by Lei n.º 9/2015, DSAJ annotated consolidated text (bo.dsaj.gov.mo/bo/i/99/50/lei04.asp, fetched 2026-11-22, notes up to Lei n.º 24/2024), in force 2026: drinks of 30 % vol or more 10 % CIF plus MOP 20,00 per litre; cigarettes MOP 1,50 per unit. Conditions: specific duty on cigarettes per stick: modelled; specific duty on drinks >= 30 % vol: modelled; 10 % ad valorem on CIF: not modelled in rules (handled in qualifiedExcise2025 for 2025/2026 imports with CIF input); rice wine exclusion: not modelled.: "Bebidas com teor alcolico, em volume superior ou igual a 30% (a 20.), excepto vinho de arroz</td> <td align="center" class="style1">2205<b>; </b>2206<b>; </b>2208</td> <td align="center" class="style1">10%</td> <td align="center" class="style1">20.00</td> <td class="style1">Todas as bebidas alcolicas com teor alcolico, em volume, superior ou igual a 30%, independentemente da substncia fermentada o". Reviewed.C. -/
-- provenance: statute (Grupo III b) '2402.20.00; 2402.90.00 1,50/unidade' -> 150/100 MOP per stick; Grupo II '30%' ... '20.00' (Patacas/litro) -> MOP 20 per litre from 30 % vol, i.e. abv basis points > 2999; -1 is the kernel default meaning no strength floor for cigarettes)
theorem anchor_CnmoGlobal_Consumption_rules_o5c : (CnmoGlobal.Consumption.rules.map (fun e => (e.perUnitNum, e.perUnitDen, e.minAbvBp))) = [(150, 100, -1), (20, 1, 2999)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mo_lei13_2025_orcamento2026_dsaj.html (sha256 8c3a7af3d255c2cb, offset 18619), in force: Lei n.º 13/2025 art. 12 (Orçamento 2026), year 2026: "sobre o valor at $6 000 000,00" -- text 6000000 x 1 = 6000000. Reviewed. -/
theorem anchor_CnmoGlobal_Y2026_moSeloHomeExemption26 : CnmoGlobal.Y2026.moSeloHomeExemption26 = 6000000 := by decide
