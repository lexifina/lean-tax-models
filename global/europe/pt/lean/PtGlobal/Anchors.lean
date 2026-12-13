import PtGlobal.Capital
import PtGlobal.Consumption
import PtGlobal.Corporate
import PtGlobal.CxeConcepts
import PtGlobal.Other
import PtGlobal.ParallelEmployment
import PtGlobal.Property
import PtGlobal.Social
import PtGlobal.Y2026.Corporate
import PtGlobal.Y2026.Pit.Household
import PtGlobal.Y2026.Pit.Params
import PtGlobal.Y2026.Pit.Years
import PtGlobal.Y2026.Property

/-!
# PtGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_circ_artigo-050-a.md (sha256 fc0f871a9e2f9832, offset 4107), in force: 2026: "DQ/DT x RT x 85 %". Reviewed. -/
-- provenance: statute (CIRC art. 50.º-A n.º 8: «DQ/DT x RT x 85 %» -> ip 8500 bp; art. 51.º n.º 1 a) «não inferior a 10 %» -> 1000 bp, b) held «durante o ano anterior» -> 365 days; art. 51.º-C n.º 1 same conditions for gains; art. 69.º «pelo menos, 75 %» -> 7500 bp)
theorem anchor_pt_params26 : PtGlobal.CxeConcepts.params26.ip.map (·.tiers) = some [((-1), 8500)] ∧ PtGlobal.CxeConcepts.params26.div.map (·.tiers) = some [(1000, (-1), 365, 10000)] ∧ PtGlobal.CxeConcepts.params26.gain.map (·.tiers) = some [(1000, (-1), 365, 10000)] ∧ PtGlobal.CxeConcepts.params26.grp.map (·.minStakeBp) = some 7500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iuc10_portal.txt (sha256 506a974d305e2e98, offset 1595), in force: 2026: "1,00 2008................................................................................................ 1,05 2009................................................................................................ 1,10 2010 e seguintes............................................................................ 1,15". Reviewed. -/
-- provenance: statute (Código do IUC art. 10.º n.º 3 coefficients: 2007 1,00; 2008 1,05; 2009 1,10; 2010 e seguintes 1,15 -> 100/105/110/115; electric row (art. 5.º n.º 1 e) exempt) has no parts, default 10000)
theorem anchor_pt_p11ptVeh : PtGlobal.Other.p11ptVeh.map (·.multiplierBp) = [10000, 115, 115, 115, 110, 105, 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pt_portaria_480-A_2025_1_ias2026_dre_20261127.txt (sha256 498b7e3b324f2128, offset 2379), in force: 2026: "O valor do IAS para o ano de 2026 é de € 537,13.". Reviewed. -/
-- provenance: statute (Portaria 480-A/2025/1 art. 2.º IAS 2026 € 537,13; CRC art. 140.º n.º 2 «seis vezes o valor do IAS» = 3 222,78; CRC 168.º n.º 7 10 % above 80 %, else 7 %. 2026, share 90, revenue 3 223: client 3223*90/100 = 2900, 10 % = 290; revenue 3 222 < 3 222,78: none; 2025 (IAS 522,50, 6x = 3 135), revenue 3 200: client 2880, 10 % = 288; 2026 share 70 revenue 54 321: client 38024, 7 % = 2661,68 -> 2662)
def o5ptG (y : Nat) (sh rev : Int) : TaxKernel.Global.CanonGlobal := { id := "t", year := y, entity := .household, household := { id := "t", raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("mainClientShare", Lean.toJson sh), ("businessRevenue", Lean.toJson rev)]])] }, raw := Lean.Json.mkObj [] }
theorem anchor_pt_contractingEntityCharges : (PtGlobal.Social.contractingEntityCharges (o5ptG 2026 90 3223)).map (·.due) = [290] ∧ (PtGlobal.Social.contractingEntityCharges (o5ptG 2026 90 3222)).map (·.due) = [] ∧ (PtGlobal.Social.contractingEntityCharges (o5ptG 2025 90 3200)).map (·.due) = [288] ∧ (PtGlobal.Social.contractingEntityCharges (o5ptG 2026 70 54321)).map (·.due) = [2662] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/civa18_portal_20261211.txt (sha256 60b93987218dd566, offset 788), in force: CIVA art. 18.º n.º 1, AT Códigos tributários page (read 2026-12-11): "a taxa de 6%; b) Para as importações, transmissões de bens e prestações de serviços constantes da lista II anexa a este diploma, a taxa de 13%; c) Para as restantes importações, transmissões de bens e prestações de serviços, a taxa de 23%". Reviewed. -/
theorem anchor_PtGlobal_Consumption_vat : PtGlobal.Consumption.vat.standard = 2300 ∧ PtGlobal.Consumption.vat.reduced = 1300 ∧ PtGlobal.Consumption.vat.superReduced = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs68_portal_20261211.txt (sha256 fdf6946e3b7535f3, offset 783), in force: CIRS, Autoridade Tributária "Códigos tributários" page (read 2026-12-11), art. 68.º n.º 1 as written by Decreto-Lei n.º 212/2026 (applies to 2026 income); table cells and zero-width spaces: no text_values: "Até 8 342 ​12,20 12,200 De mais de 8 342 até 12 587 15,20 13,212​ De mais de 12 587 até 17 838 20,70 ​ 15,416 De mais de 17 838 até 23 089 23,60 17,277 De mais de 23 089 até 29 397 30​,60 20,136 De mais de 29 397 até 43 090 34,60 24,732 De mais de 43 090 até 46 566 43,10 26,103 De mais de 46 566​ até 86 634 44,60 34,658 ​ Superior a 86 634 48,00". Reviewed. -/
theorem anchor_PTTax26_y2026_art68 : PTTax26.y2026.bands = TaxKernel.Schedule.ofList [(0, 1220), (834200, 1520), (1258700, 2070), (1783800, 2360), (2308900, 3060), (2939700, 3460), (4309000, 4310), (4656600, 4460), (8663400, 4800)] ∧ PTTax26.y2026.rows = [(8342, 15200, 12200), (12587, 20700, 13212), (17838, 23600, 15416), (23089, 30600, 17277), (29397, 34600, 20136), (43090, 43100, 24732), (46566, 44600, 26103), (86634, 48000, 34658)] ∧ PTTax26.y2026.firstRate = 12200 ∧ PTTax26.y2026.lim1 = 834200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs70_portal_20261211.txt (sha256 d92d82859a29a801, offset 625), in force: CIRS, Autoridade Tributária "Códigos tributários" page (read 2026-12-11), art. 70.º n.º 1 (IAS 2026 537,13, Portaria 480-A/2025/1, not saved): "O valor de referência do mínimo de existência é igual ao maior valor entre 12 880 € e 1,5 × 14 × IAS". Reviewed. -/
theorem anchor_PTTax26_y2026_art70 : PTTax26.y2026.meRef = max 1288000 (15 * 14 * PTTax26.y2026.ias / 10) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs25_portal_20261211.txt (sha256 4c7c7405a9043765, offset 824), in force: CIRS, Autoridade Tributária "Códigos tributários" page (read 2026-12-11), art. 25.º n.º 1 a): "a) 8,54 vezes o valor do IAS". Reviewed. -/
theorem anchor_PTTax26_y2026_art25 : PTTax26.y2026.dedEsp = 854 * PTTax26.y2026.ias / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/circ87_portal_20261211.txt (sha256 2668851dd6e97c33, offset 3517), in force: CIRC, Autoridade Tributária "Códigos tributários" page (read 2026-12-11), art. 87.º n.º 1 with Lei 64/2025 art. 3.º n.º 2 (19 % for periods starting in 2026); n.º 2: 15 % on the first 50 000 € (PME): "2 - Nos períodos de tributação que se iniciem durante o ano de 2026, a taxa prevista nos n.os 1 e 5 do artigo 87.º do Código do IRC é de 19 %". Reviewed. -/
theorem anchor_PtGlobal_Y2026_Corporate_cit26 : PtGlobal.Y2026.Corporate.cit26.sched = TaxKernel.Schedule.flat 1900 ∧ PtGlobal.Y2026.Corporate.cit26.smallSched = TaxKernel.Schedule.ofList [(0, 1500), (50000, 1900)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs78e_portal_20261211.txt (sha256 a36a247bda0ffbf7, offset 2166), in force: CIRS art. 78.º-E n.º 1 (15 %, € 296), Portal das Finanças (AT) consolidated code text, fetched 2026-12-11 (in force for 2026): "na parte que respeitem a juros das correspondentes dívidas, até ao limite de (euro) 296". Reviewed. -/
theorem anchor_PTTax26_homeLoanInterestCredit : PTTax26.homeLoanInterestCredit 100000 (2 * 100 * 30000) 1 (100 * 8342) = 100000 * 15 / 100 ∧ PTTax26.homeLoanInterestCredit 1000000 (2 * 100 * 30000) 1 (100 * 8342) = 296 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs68a_portal_20261211.txt (sha256 953f437db9828db4, offset 861), in force: CIRS art. 68.º-A n.º 1, Portal das Finanças (AT) consolidated code text, fetched 2026-12-11 (in force for 2026): "De mais de 80 000 até 250 000 . . . . . . . . . . . . . . . . 2,5 Superior a 250 000 . . . . . . . . . . . . . . . . . . . . . . . . . . 5". Reviewed. -/
theorem anchor_PTTax26_solidarity : PTTax26.solidarity = TaxKernel.Schedule.ofList [(0, 0), (80000 * 100, 25 * 10), (250000 * 100, 5 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs12b_portal_20261211.txt (sha256 988592bd0e7ca5b3, offset 1938), in force: CIRS art. 12.º-B n.º 5 (Lei 45-A/2024), Portal das Finanças (AT) consolidated code text, fetched 2026-12-11 (in force for 2026): "a) 100 % no primeiro ano de obtenção de rendimentos; b) 75 % do segundo ao quarto ano de obtenção de rendimentos; c) 50 % do quinto ao sétimo ano de obtenção de rendimentos; d) 25 % do oitavo ao décimo ano de obtenção de rendimentos.". Reviewed. -/
theorem anchor_PTTax26_jovemPct : PTTax26.jovemPct 1 = 100 ∧ PTTax26.jovemPct 2 = 75 ∧ PTTax26.jovemPct 4 = 75 ∧ PTTax26.jovemPct 5 = 50 ∧ PTTax26.jovemPct 7 = 50 ∧ PTTax26.jovemPct 8 = 25 ∧ PTTax26.jovemPct 10 = 25 ∧ PTTax26.jovemPct 11 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cimt17_portal_20261211.txt (sha256 c42a10c83888c949, offset 1190), in force: CIMT art. 17.º n.º 1 a) (Lei n.º 73-A/2025), AT portal text fetched 2026-12-11: "De mais de 660 982 e até 1 150 853 (a) 6 (taxa única) (b) Superior a 1 150 853 (a) 7,5 (taxa única)". Reviewed. -/
theorem anchor_PtGlobal_Y2026_Property_imtWhole26 : PtGlobal.Y2026.Property.imtWhole26 660982 [(0, 0), (106346, 200), (145470, 500), (198347, 700), (330539, 800)] 700000 = 700000 * 6 / 100 ∧ PtGlobal.Y2026.Property.imtWhole26 660982 [(0, 0), (106346, 200), (145470, 500), (198347, 700), (330539, 800)] 2000000 = 2000000 * 75 / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs72_portal_20261211.txt (sha256 ef2a00c1f62492b6, offset 632), in force: CIRS art. 72.º n.º 1 c), AT portal consolidated text fetched 2026-12-11 (family carried to 2026: .same): "1 - São tributados à taxa autónoma de 28 %: a) (Revogada.) (Revogação pela Lei n.º 24-D/2022, de 30 de dezembro) ​ b) Outros rendimentos auferidos por não residentes em território português que não sejam imputáveis a estabelecimento estável nele situado e que não sejam sujeitos a retenção na fonte às taxas liberatórias; c) O saldo positivo entre as mais-valias e menos-valias". Reviewed. -/
theorem anchor_PtGlobal_Capital_p6cgSecTax : PtGlobal.Capital.p6cgSecTax 1000000 = 1000000 * 28 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs71_portal_20261211.txt (sha256 d407be43413ef3b8, offset 617), in force: CIRS art. 71.º n.º 1 (28 %) and n.º 4 (25 %), AT portal consolidated text fetched 2026-12-11 (family carried to 2026: .same): "1 - Estão sujeitos a retenção na fonte a título definitivo, à taxa liberatória de 28 %:". Reviewed. -/
theorem anchor_PtGlobal_Corporate_p9whti_a : (PtGlobal.Corporate.p9whti.rules.map (·.rateBp)).take 2 = [28 * 100, 28 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cirs71_portal_20261211.txt (sha256 d407be43413ef3b8, offset 1598), in force: CIRS art. 71.º n.º 4, AT portal consolidated text fetched 2026-12-11 (family carried to 2026: .same): "4 - Estão sujeitos a retenção na fonte a título definitivo, à taxa liberatória de 25 %, os seguintes rendimentos obtidos em território português por não residentes". Reviewed. -/
theorem anchor_PtGlobal_Corporate_p9whti_b : ((PtGlobal.Corporate.p9whti.rules.map (·.rateBp)).drop 2).take 2 = [25 * 100, 25 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cimi135f_portal_20261211.txt (sha256 8c074cf374933717, offset 804), in force: Código do IMI art. 135.º-F n.º 1-2 (and n.º 3: 1,5 % above 2 000 000 €), AT portal consolidated text fetched 2026-12-11 (family carried to 2026: .same): "0,7 % às pessoas singulares e heranças indivisas. 2 - Ao valor tributável, determinado nos termos do n.º 1 do artigo 135.º-C, superior a 1 000 000 (euro) e igual ou inferior a 2 000 000 (euro), ou o dobro destes valores quando seja exercida a opção prevista no n.º 1 do artigo 135.º-D, é aplicada a taxa marginal de 1 %". Reviewed. -/
theorem anchor_PtGlobal_Property_p13ptAimi : PtGlobal.Property.p13ptAimi.sched = TaxKernel.Schedule.ofList [(0, 0), (600000, 7 * 10), (1000000, 1 * 100), (2000000, 15 * 10)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/crc_art053_gl_20261212.md (sha256 4fe52baf77a0f841, offset 52), in force: Global law portugal-law (Diário da República, Legislação Consolidada), Código dos Regimes Contributivos (Lei 110/2009) as consolidated: art. 53.º employer 23,75 % (worker 11 %): "A taxa contributiva global do regime geral correspondente ao elenco das eventualidades protegidas é de 34,75 %, cabendo 23,75 % à entidade empregadora e 11 % ao trabalhador". Reviewed. -/
theorem anchor_PtGlobal_Social_c0_a21 : PtGlobal.Social.c0.sched = TaxKernel.Schedule.flat 2375 ∧ PtGlobal.Social.c0.ceiling = -1 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/crc_art168_gl_20261212.md (sha256 8f01277e3db76b99, offset 76), in force: Global law portugal-law (Diário da República, Legislação Consolidada), Código dos Regimes Contributivos (Lei 110/2009) as consolidated: art. 168.º n.º 1 21,4 % on the art. 162.º n.º 1 a) relevant income of 70 % of services (below the art. 163.º n.º 5 cap of 12 x IAS, not anchored here): "1 - A taxa contributiva a cargo dos trabalhadores independentes é fixada em 21,4 %.". Reviewed. -/
theorem anchor_PTTax26_ssIndependent_a21 : PTTax26.ssIndependent 1000000 PTTax26.y2026 = 1000000 * 70 / 100 * 214 / 1000 ∧ PTTax26.ssIndependent 2000000 PTTax26.y2026 = 2000000 * 70 / 100 * 214 / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl176_2003_art014_v20230101_portugal-law_704c2ca50a2f.md (sha256 7517973660e84ee1, offset 621), in force: Global law portugal-law: DL 176/2003 art. 14 n.º 2 (wording of Lei 24-D/2022, in force 2023-01-01; saved by A20): escalão limits 0,5 / 1 / 1,7 / 2,5 (tenths): "1.º escalão - rendimentos iguais ou inferiores a 0,5; 2.º escalão - rendimentos superiores a 0,5 e iguais ou inferiores a 1; 3.º escalão - rendimentos superiores a 1 e iguais ou inferiores a 1,7; 4.º escalão - rendimentos superiores a 1,7 e iguais ou inferiores a 2,5; 5.º escalão - rendimentos superiores a 2,5.". Reviewed. -/
theorem anchor_PTTax26_abonoLimitsTenths_a21 : PTTax26.abonoLimitsTenths = [5, 10, 17, 25] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pt_portaria_480-A_2025_1_ias2026_dre_20261127.txt (sha256 498b7e3b324f2128, offset 2330), in force: Portaria n.º 480-A/2025/1, de 30 de dezembro (Diário da República 1.ª série, suplemento, n.º 250; copied by A25 from exchange/law/PT + ARCHIVE_INDEX) art. 2.º: IAS 2026 € 537,13 (the y2026 field ias; y2026madeira / y2026azores carry the same): "Artigo 2.º Valor do indexante dos apoios sociais O valor do IAS para o ano de 2026 é de € 537,13.". Reviewed. -/
theorem anchor_PTTax26_y2026_ias_a25 : PTTax26.y2026.ias = 53713 ∧ PTTax26.y2026madeira.ias = 53713 ∧ PTTax26.y2026azores.ias = 53713 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pt_portaria_480-A_2025_1_ias2026_dre_20261127.txt (sha256 498b7e3b324f2128, offset 2379), in force: Portaria 480-A/2025/1 art. 2.º, IAS for 2026 (in force 2026-01-01). Conditions: IAS value only: modelled; 2025 value 522,50 kept for year 2025.: "O valor do IAS para o ano de 2026 é de € 537,13". Reviewed.B. -/
-- provenance: statute (Portaria 480-A/2025/1 art. 2.º: IAS 2026 € 537,13 = 53713 cents)
theorem anchor_PtGlobal_ParallelEmployment_iasFor_o5b : PtGlobal.ParallelEmployment.iasFor 2026 = some 53713 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/crc163_mirror_20261213.md (sha256 b16daf55fcc209e3, offset 732), in force: CRC art. 163(3) and (5) as in the portugal-law mirror (in force 2026). Conditions: organised-accounting base monthly floor 1,5 IAS: modelled (x12 annual); cap 12 IAS: modelled; set in October for next year: not modelled (priorProfit input).: "com o limite mínimo de 1,5 vezes o valor do IAS". Reviewed.B. -/
-- provenance: statute (CRC art. 163(3) floor 1,5 x IAS/month = 18 IAS/yr; 18 x 53713 x 0,214 = 206902)
theorem anchor_PTTax26_ssAccounting_o5b : PTTax26.ssAccounting 500000 PTTax26.y2026 = 206902 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iuc10_mirror_20261213.md (sha256 ea2807c7903d7b2c, offset 241), in force: Código do IUC (anexo II Lei 22-A/2007) art. 10.º n.º 1-2, portugal-law mirror commit 51db8b0 (current text, 2026). Conditions: category B, first registration from 1.7.2007: modelled; NEDC vs WLTP column by registration year: modelled (WLTP from 2020); taxas adicionais only after 1.1.2017: modelled; 'Até' inclusive / 'Mais de' exclusive boundaries: checked at both sides.: "Até 1 250...31,77". Reviewed.B. -/
-- provenance: statute (Código do IUC art. 10.º: cilindrada: até 1 250 31,77; até 1 750 63,74; até 2 500 127,35; mais de 2 500 435,84 (cents))
theorem anchor_PtGlobal_Other_p11ptCc_o5b : [1250, 1251, 1750, 1751, 2500, 2501].map PtGlobal.Other.p11ptCc.amount = [3177, 6374, 6374, 12735, 12735, 43584] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iuc10_mirror_20261213.md (sha256 ea2807c7903d7b2c, offset 258), in force: Código do IUC (anexo II Lei 22-A/2007) art. 10.º n.º 1-2, portugal-law mirror commit 51db8b0 (current text, 2026). Conditions: category B, first registration from 1.7.2007: modelled; NEDC vs WLTP column by registration year: modelled (WLTP from 2020); taxas adicionais only after 1.1.2017: modelled; 'Até' inclusive / 'Mais de' exclusive boundaries: checked at both sides.: "Até 120 ...Até 140...65,15". Reviewed.B. -/
-- provenance: statute (Código do IUC art. 10.º: NEDC CO2: até 120 65,15; até 180 97,63; até 250 212,04; mais de 250 363,25)
theorem anchor_PtGlobal_Other_p11ptCo2N_o5b : [120, 121, 180, 181, 250, 251].map PtGlobal.Other.p11ptCo2N.amount = [6515, 9763, 9763, 21204, 21204, 36325] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iuc10_mirror_20261213.md (sha256 ea2807c7903d7b2c, offset 337), in force: Código do IUC (anexo II Lei 22-A/2007) art. 10.º n.º 1-2, portugal-law mirror commit 51db8b0 (current text, 2026). Conditions: category B, first registration from 1.7.2007: modelled; NEDC vs WLTP column by registration year: modelled (WLTP from 2020); taxas adicionais only after 1.1.2017: modelled; 'Até' inclusive / 'Mais de' exclusive boundaries: checked at both sides.: "Mais de 140 até 205...97,63". Reviewed.B. -/
-- provenance: statute (Código do IUC art. 10.º: WLTP CO2: até 140 65,15; até 205 97,63; até 260 212,04; mais de 260 363,25)
theorem anchor_PtGlobal_Other_p11ptCo2W_o5b : [140, 141, 205, 206, 260, 261].map PtGlobal.Other.p11ptCo2W.amount = [6515, 9763, 9763, 21204, 21204, 36325] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iuc10_mirror_20261213.md (sha256 ea2807c7903d7b2c, offset 815), in force: Código do IUC (anexo II Lei 22-A/2007) art. 10.º n.º 1-2, portugal-law mirror commit 51db8b0 (current text, 2026). Conditions: category B, first registration from 1.7.2007: modelled; NEDC vs WLTP column by registration year: modelled (WLTP from 2020); taxas adicionais only after 1.1.2017: modelled; 'Até' inclusive / 'Mais de' exclusive boundaries: checked at both sides.: "Mais de 180 até 250...Mais de 205 até 260...31,77Mais de 250...Mais de 260...63,74". Reviewed.B. -/
-- provenance: statute (Código do IUC art. 10.º: n.º 2 NEDC: mais de 180 até 250 31,77; mais de 250 63,74)
theorem anchor_PtGlobal_Other_p11ptAddN_o5b : [180, 181, 250, 251].map PtGlobal.Other.p11ptAddN.amount = [0, 3177, 3177, 6374] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iuc10_mirror_20261213.md (sha256 ea2807c7903d7b2c, offset 815), in force: Código do IUC (anexo II Lei 22-A/2007) art. 10.º n.º 1-2, portugal-law mirror commit 51db8b0 (current text, 2026). Conditions: category B, first registration from 1.7.2007: modelled; NEDC vs WLTP column by registration year: modelled (WLTP from 2020); taxas adicionais only after 1.1.2017: modelled; 'Até' inclusive / 'Mais de' exclusive boundaries: checked at both sides.: "Mais de 180 até 250...Mais de 205 até 260...31,77Mais de 250...Mais de 260...63,74". Reviewed.B. -/
-- provenance: statute (Código do IUC art. 10.º: n.º 2 WLTP: mais de 205 até 260 31,77; mais de 260 63,74)
theorem anchor_PtGlobal_Other_p11ptAddW_o5b : [205, 206, 260, 261].map PtGlobal.Other.p11ptAddW.amount = [0, 3177, 3177, 6374] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/portaria_6B_2025_1_dr.txt (sha256 3e3d2b915e92273d, offset 2354), in force: Portaria 6-B/2025/1 art. 2.º (IAS 2025). The 2026 assessment covers services of 2025 (CRC 150.º(3), 155.º(3) 'reportam-se ao ano civil anterior'), so the 2025 IAS applies to the CRC 140.º(2) six-IAS test in assessment year 2026 (reading: IAS of the service year; to confirm). Conditions: six-IAS threshold: modelled; >50 % dependency: modelled; group of companies (140.º(3)): input groupServiceCents.: "O valor do IAS para o ano de 2025 é de € 522,50". Reviewed.B. -/
-- provenance: statute (Portaria 6-B/2025/1 art. 2.º: IAS 2025 € 522,50 = 52250 cents, for services of 2025 assessed in 2026)
theorem anchor_PtGlobal_Social_assessmentIas_o5b : PtGlobal.Social.assessmentIas 2026 = some 52250 := by decide
