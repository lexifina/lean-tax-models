import PtGlobal.Capital
import PtGlobal.Consumption
import PtGlobal.Corporate
import PtGlobal.Property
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
