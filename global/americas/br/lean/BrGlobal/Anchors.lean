import BrGlobal.Capital
import BrGlobal.Corporate
import BrGlobal.Cover
import BrGlobal.HouseholdConcepts
import BrGlobal.SharedWiring
import BrGlobal.Social
import BrGlobal.Transfers
import BrGlobal.Y2026.PitLine
import BrGlobal.Y2026.Property
import BrGlobal.Y2026.Req57SimplesSublimit
import BrGlobal.Y2026.Req61IbsCbsVehicle
import BrGlobal.Y2026.Social

/-!
# BrGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l9250_planalto_20261211.txt (sha256 a7327c4e57b22db0, offset 50346), in force: Lei 9.250/1995 art. 11-A (incluído pela Lei 15.270/2025), Planalto compilation, from exercício 2027 / ano-calendário 2026; § 2: no reduction above R$ 88.200,00: "até R$ 60.000,00 até R$ 2.694,15 (de modo que o imposto devido seja zero) de R$ 60.000,01 até R$ 88.200,00 R$ 8.429,73 - (0,095575 x rendimentos tributáveis sujeitos ao ajuste anual)". Reviewed. -/
theorem anchor_BrGlobal_Y2026_reduction26 : BrGlobal.Y2026.reduction26 6000000 = 269415 ∧ BrGlobal.Y2026.reduction26 7000000 = 842973 - 669025 ∧ BrGlobal.Y2026.reduction26 8820001 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l9250_planalto_20261211.txt (sha256 a7327c4e57b22db0, offset 49269), in force: Lei 9.250/1995 art. 10 X (redação da Lei 15.270/2025), Planalto compilation: "X - R$ 17.640,00 (dezessete mil, seiscentos e quarenta reais) a partir do ano-calendário de 2026". Reviewed. -/
theorem anchor_BrGlobal_Y2026_simplifiedCap26 : BrGlobal.Y2026.simplifiedCap26 = 1764000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l8981.txt (sha256 9794bbf3da44285b, offset 14053), in force: Lei 8.981/1995 art. 21 I-IV, redação da Lei 13.259/2016 (Planalto compiled text): 15 / 17,5 / 20 / 22,5 % at R$ 5 / 10 / 30 million: "I - 15% (quinze por cento) sobre a parcela dos ganhos que não ultrapassar R$ 5.000.000,00 (cinco milhões de reais); (Redação dada pela Lei nº 13.259, de 2016) Produção de efeito II - 20% (vinte por cento) sobre a parcela dos ganhos que exceder R$ 1.000.000,00 (um milhão de reais) e não ultrapassar R$ 5.000.000,00 (cinco milhões de reais); (Incluído pela Medida Provisória nº 692, de 2015) (Produção". Reviewed. -/
theorem anchor_BrGlobal_Capital_gcSched : BrGlobal.Capital.gcSched = TaxKernel.Schedule.ofList [(0, 1500), (5000000, 1750), (10000000, 2000), (30000000, 2250)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l9424.txt (sha256 e8dbe92531017395, offset 24319), in force: Lei 9.424/1996 art. 15 (Planalto compiled text): 2,5 %: "Art 15. O Salário-Educação, previsto no art. 212, § 5º, da Constituição Federal e devido pelas empresas, na forma em que vier a ser disposto em regulamento, é calculado com base na alíquota de 2,5% (dois e meio por cento)". Reviewed. -/
theorem anchor_BrGlobal_Social_salEdu : BrGlobal.Social.salEdu.sched = TaxKernel.Schedule.flat 250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l8212cons.txt (sha256 31c6b534c587394e, offset 55284), in force: Lei 8.212/1991 art. 22 II a)-c), redação da Lei 9.732/1998 (Planalto compiled text): 1 / 2 / 3 %: "a) 1% (um por cento) para as empresas em cuja atividade preponderante o risco de acidentes do trabalho seja considerado leve; b) 2% (dois por cento) para as empresas em cuja atividade preponderante esse risco seja considerado médio; c) 3% (três por cento) para as empresas em cuja atividade preponderante esse risco seja considerado grave.". Reviewed. -/
theorem anchor_BrGlobal_Social_ratForRisk : (BrGlobal.Social.ratForRisk (TaxKernel.Global.RiskClassIn.num 1)).map (·.sched) = some (TaxKernel.Schedule.flat 100) ∧ (BrGlobal.Social.ratForRisk (TaxKernel.Global.RiskClassIn.num 2)).map (·.sched) = some (TaxKernel.Schedule.flat 200) ∧ (BrGlobal.Social.ratForRisk (TaxKernel.Global.RiskClassIn.num 3)).map (·.sched) = some (TaxKernel.Schedule.flat 300) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l9250_planalto_20261211.txt (sha256 a7327c4e57b22db0, offset 65782), in force: Lei 9.250/1995 art. 16-A § 2º I-II as added by Lei 15.270/2025 (from calendar year 2026; Planalto compiled text fetched 2026-12-11): 10 % from R$ 1 200 000, linear (REND/60 000) - 10 % above R$ 600 000; points 600 000 / 900 000 / 1 200 000 / 2 000 000: "§ 2º A alíquota da tributação mínima do Imposto sobre a Renda das Pessoas Físicas será fixada com base nos rendimentos apurados nos termos do § 1º deste artigo, observado o seguinte: (Incluído pela Lei nº 15.270, de 2025) Produção de efeitos I - para rendimentos iguais ou superiores a R$ 1.200.000,00 (um milhão e duzentos mil reais), a alíquota será de 10% (dez por cento); e (Incluído pela Lei nº ". Reviewed. -/
theorem anchor_BrGlobal_Cover_irpfmSchedule : BrGlobal.Cover.irpfmSchedule 600000 = 0 ∧ BrGlobal.Cover.irpfmSchedule 900000 = 900000 * 5 / 100 ∧ BrGlobal.Cover.irpfmSchedule 1200000 = 1200000 * 10 / 100 ∧ BrGlobal.Cover.irpfmSchedule 2000000 = 2000000 * 10 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lcp224_planalto_20261211.txt (sha256 3268e8dab45a49af, offset 24094), in force: LC 224/2025 art. 8 (new § 2 of Lei 9.249/1995 art. 9: JCP withheld at 17,5 %), in force for 2026 under its art. 14; Planalto text (Latin-1 decoded with replacement characters): "9.249, de 26 de dezembro de 1995, passa a vigorar com a seguinte reda��o: �Art. 9� ...................................................................................................................................... ............................................................................................................................................................. � 2� Os juros ficar�o su". Reviewed. -/
theorem anchor_BrGlobal_Cover_jcpBp : BrGlobal.Cover.jcpBp 2026 = 1750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sp_lei6989_iptu.txt (sha256 dc893044359c66dc, offset 15624), in force: Lei municipal SP 6.989/1966 (IPTU), art. 7º-A / 8º-A tables in the wording of Lei 15.889/2013 (latest wording in the municipal catalogue, saved 11.12.2026); base rates art. 7º 1,0 % (residential) and art. 8º 1,5 % (other): art. 7º-A: "até R$ 150.000,00 - 0,3% acima de R$ 150.000,00 até R$ 300.000,00 - 0,1% acima de R$ 300.000,00 até R$ 600.000,00 + 0,1% acima de R$ 600.000,00 até R$ 1.200.000,00 + 0,3% acima de R$ 1.200.000,00 + 0,5%.(Redação dada pela Lei nº 15.889/2013 ) Art. 8º". Reviewed. -/
theorem anchor_BrGlobal_Transfers_resSched : BrGlobal.Transfers.resSched = TaxKernel.Schedule.ofList [(0, 100 - 30), (150000, 100 - 10), (300000, 100 + 10), (600000, 100 + 30), (1200000, 100 + 50)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sp_lei6989_iptu.txt (sha256 dc893044359c66dc, offset 19298), in force: Lei municipal SP 6.989/1966 (IPTU), art. 7º-A / 8º-A tables in the wording of Lei 15.889/2013 (latest wording in the municipal catalogue, saved 11.12.2026); base rates art. 7º 1,0 % (residential) and art. 8º 1,5 % (other): art. 8º-A: "até R$ 150.000,00 - 0,4% acima de R$ 150.000,00 até R$ 300.000,00 - 0,2% acima de R$ 300.000,00 até R$ 600.000,00 0,0% acima de R$ 600.000,00 até R$ 1.200.000,00 + 0,2% acima de R$ 1.200.000,00 + 0,4%.(Redação dada pela Lei nº 15.889/2013 ) SEÇÃO III Sujeito Passivo Art. 9º". Reviewed. -/
theorem anchor_BrGlobal_Transfers_otherSched : BrGlobal.Transfers.otherSched = TaxKernel.Schedule.ofList [(0, 150 - 40), (150000, 150 - 20), (300000, 150), (600000, 150 + 20), (1200000, 150 + 40)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sp_lei11154_itbi.txt (sha256 137435a692958d6b, offset 17974), in force: Lei municipal SP 11.154/1991 art. 10 II in the wording of Lei 16.098/2014 (latest wording in the municipal catalogue, saved 11.12.2026): "II - nas demais transmissões, pela alíquota de 3% (três por cento).(Redação dada pela Lei n° 16.098/2014 )". Reviewed. -/
theorem anchor_BrGlobal_Transfers_itbi : BrGlobal.Transfers.itbi.sched = TaxKernel.Schedule.flat (3 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lei9249-1995_art03_gl_20261212.md (sha256 ffbf8e5e894bfe02, offset 0), in force: Global law brazil-law (Planalto compiled text): Lei 9.249/1995 art. 3: caput IRPJ 15 %, § 1º adicional 10 % above R$ 20.000 a month (R$ 240.000 a year); the 30 % loss limit (lossExcessBp) rests on Lei 9.065/1995 art. 15, not anchored: "Art. 3º A alíquota do imposto de renda das pessoas jurídicas é de quinze por cento. § 1º A parcela do lucro real, presumido ou arbitrado, que exceder o valor resultante da multiplicação de R$ 20.000,00 (vinte mil reais) pelo número de meses do respectivo período de apuração, sujeita-se à incidência de adicional de imposto de renda à alíquota de dez por cento.". Reviewed. -/
theorem anchor_BrGlobal_Corporate_regime_a21 : BrGlobal.Corporate.regime.sched = TaxKernel.Schedule.ofList [(0, 15 * 100), (20000 * 12, (15 + 10) * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lei9249-1995_art03_gl_20261212.md (sha256 ffbf8e5e894bfe02, offset 84), in force: Global law brazil-law (Planalto compiled text): Lei 9.249/1995 art. 3 § 1º: R$ 20.000 times the months of the period (12 by default): "§ 1º A parcela do lucro real, presumido ou arbitrado, que exceder o valor resultante da multiplicação de R$ 20.000,00 (vinte mil reais) pelo número de meses do respectivo período de apuração". Reviewed. -/
theorem anchor_BrGlobal_Corporate_adicionalThreshold_a21 : BrGlobal.Corporate.adicionalThreshold { id := "", household := default, raw := Lean.Json.null } = 20000 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lc214-2025_art346_gl_20261212.md (sha256 281657017c976dbd, offset 0), in force: Global law brazil-law (Planalto compiled text): LC 214/2025 art. 346: CBS 0,9 % in 2026: "Art. 346. Em relação aos fatos geradores ocorridos de 1º de janeiro a 31 de dezembro de 2026, a CBS será cobrada mediante aplicação da alíquota de 0,9% (nove décimos por cento).". Reviewed. -/
theorem anchor_BrGlobal_Y2026_Req61IbsCbsVehicle_cbs2026RateBp_a21 : BrGlobal.Y2026.Req61IbsCbsVehicle.cbs2026RateBp = 9 * 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lc214-2025_art149_gl_20261212.md (sha256 b0405a3c130e0170, offset 1584), in force: Global law brazil-law (Planalto compiled text): LC 214/2025 art. 149 § 2º II: price ceiling R$ 200.000,00, benefit limited to R$ 100.000,00: "II – na hipótese do inciso II do caput deste artigo, a automóvel cujo preço de venda ao consumidor, incluídos os tributos incidentes caso não houvesse as reduções e não incluídos os custos necessários para a adaptação a que se refere o § 3º deste artigo, não seja superior a R$ 200.000,00 (duzentos mil reais), limitado o benefício ao valor da operação de até R$ 100.000,00 (cem mil reais).". Reviewed. -/
theorem anchor_BrGlobal_Y2026_Req61IbsCbsVehicle_disabledPriceCap_a21 : BrGlobal.Y2026.Req61IbsCbsVehicle.disabledPriceCap = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lc214-2025_art149_gl_20261212.md (sha256 b0405a3c130e0170, offset 1584), in force: Global law brazil-law (Planalto compiled text): LC 214/2025 art. 149 § 2º II: price ceiling R$ 200.000,00, benefit limited to R$ 100.000,00: "II – na hipótese do inciso II do caput deste artigo, a automóvel cujo preço de venda ao consumidor, incluídos os tributos incidentes caso não houvesse as reduções e não incluídos os custos necessários para a adaptação a que se refere o § 3º deste artigo, não seja superior a R$ 200.000,00 (duzentos mil reais), limitado o benefício ao valor da operação de até R$ 100.000,00 (cem mil reais).". Reviewed. -/
theorem anchor_BrGlobal_Y2026_Req61IbsCbsVehicle_disabledBenefitCap_a21 : BrGlobal.Y2026.Req61IbsCbsVehicle.disabledBenefitCap = 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lc123_2006_camara_normaatualizada_20261130.txt (sha256 ae49a6aa8ac85c14, offset 12212), in force: Lei Complementar nº 123/2006, texto atualizado da Câmara dos Deputados (norma atualizada, read 30.11.2026, incl. LC 214/2025 and LC 227/2026; copied by A24 from exchange/law/BR + ARCHIVE_INDEX): art. 3º II (LC 155/2016, from 1.1.2018) EPP gross revenue up to R$ 4.800.000,00: "II - no caso de empresa de pequeno porte, aufira, em cada ano-calendário, receita bruta superior a R$ 360.000,00 (trezentos e sessenta mil reais) e igual ou inferior a R$ 4.800.000,00 (quatro milhões e oitocentos mil reais).". Reviewed. -/
theorem anchor_BrGlobal_Y2026_Req57SimplesSublimit_eppCeiling_a24 : BrGlobal.Y2026.Req57SimplesSublimit.eppCeiling = 4800000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lc123_2006_camara_normaatualizada_20261130.txt (sha256 ae49a6aa8ac85c14, offset 47267), in force: Lei Complementar nº 123/2006, texto atualizado da Câmara dos Deputados (norma atualizada, read 30.11.2026, incl. LC 214/2025 and LC 227/2026; copied by A24 from exchange/law/BR + ARCHIVE_INDEX): art. 13-A ICMS / ISS limit R$ 3.600.000,00 (from 1.1.2018): "Art. 13-A. Para efeito de recolhimento do ICMS e do ISS no Simples Nacional, o limite máximo de que trata o inciso II do caput do art. 3º será de R$ 3.600.000,00 (três milhões e seiscentos mil reais)". Reviewed. -/
theorem anchor_BrGlobal_Y2026_Req57SimplesSublimit_sublimitMandatory_a24 : BrGlobal.Y2026.Req57SimplesSublimit.sublimitMandatory = 3600000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lc123_2006_camara_normaatualizada_20261130.txt (sha256 ae49a6aa8ac85c14, offset 107681), in force: Lei Complementar nº 123/2006, texto atualizado da Câmara dos Deputados (norma atualizada, read 30.11.2026, incl. LC 214/2025 and LC 227/2026; copied by A24 from exchange/law/BR + ARCHIVE_INDEX): art. 19 caput, states with up to 1 % of GDP may adopt an ICMS sublimit of R$ 1.800.000,00 (from 1.1.2018): "Art. 19. Sem prejuízo da possibilidade de adoção de todas as faixas de receita previstas nos Anexos I a V desta Lei Complementar, os Estados cuja participação no Produto Interno Bruto brasileiro seja de até 1% (um por cento) poderão optar pela aplicação de sublimite para efeito de recolhimento do ICMS na forma do Simples Nacional nos respectivos territórios, para empresas com receita bruta anual d". Reviewed. -/
theorem anchor_BrGlobal_Y2026_Req57SimplesSublimit_sublimitOptIn_a24 : BrGlobal.Y2026.Req57SimplesSublimit.sublimitOptIn = 1800000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_inss_tabela_contribuicao_2026_govbr_20261127.txt (sha256 add426f038a448d4, offset 18989), in force: INSS, Tabela de contribuição mensal (gov.br/inss, fetched 27.11.2026; copied by A25 from exchange/law/BR + ARCHIVE_INDEX), tabelas válidas a partir da competência janeiro de 2026 (Portaria Interministerial MPS/MF 13/2026): empregado 7,5 % to R$ 1.621,00, 9 % to 2.902,84, 12 % to 4.354,27, 14 % to 8.475,55 (centavos, bp): "TABELAS VÁLIDAS A PARTIR DA COMPETÊNCIA JANEIRO DE 2026 1. Para Empregado, Empregado Doméstico e Trabalhador Avulso: Salário de Contribuição (R$) Alíquota progressiva para fins de recolhimento ao INSS Até R$ 1.621,00 7,5% De R$ 1.621,01 a R$ 2.902,84 9% De R$ 2.902,85 até R$ 4.354,27 12% De R$ 4.354,28 até R$ 8.475,55 14%". Reviewed. -/
theorem anchor_BrGlobal_Y2026_inss26_a25 : BrGlobal.Y2026.inss26.sched = TaxKernel.Schedule.ofList [(0, 75 * 10), (162100, 9 * 100), (290284, 12 * 100), (435427, 14 * 100)] ∧ BrGlobal.Y2026.inss26.ceiling = 847555 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_inss_tabela_contribuicao_2026_govbr_20261127.txt (sha256 add426f038a448d4, offset 18989), in force: INSS, Tabela de contribuição mensal (gov.br/inss, fetched 27.11.2026; copied by A25 from exchange/law/BR + ARCHIVE_INDEX), tabelas válidas a partir da competência janeiro de 2026 (Portaria Interministerial MPS/MF 13/2026): teto R$ 8.475,55: "TABELAS VÁLIDAS A PARTIR DA COMPETÊNCIA JANEIRO DE 2026 1. Para Empregado, Empregado Doméstico e Trabalhador Avulso: Salário de Contribuição (R$) Alíquota progressiva para fins de recolhimento ao INSS Até R$ 1.621,00 7,5% De R$ 1.621,01 a R$ 2.902,84 9% De R$ 2.902,85 até R$ 4.354,27 12% De R$ 4.354,28 até R$ 8.475,55 14%". Reviewed. -/
theorem anchor_BrGlobal_Y2026_Social_teto26_a25 : BrGlobal.Y2026.Social.teto26 = 847555 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_inss_tabela_contribuicao_2026_govbr_20261127.txt (sha256 add426f038a448d4, offset 18989), in force: INSS, Tabela de contribuição mensal (gov.br/inss, fetched 27.11.2026; copied by A25 from exchange/law/BR + ARCHIVE_INDEX), tabelas válidas a partir da competência janeiro de 2026 (Portaria Interministerial MPS/MF 13/2026): contribuinte individual base R$ 1.621,00 (salário mínimo 2026): "TABELAS VÁLIDAS A PARTIR DA COMPETÊNCIA JANEIRO DE 2026 1. Para Empregado, Empregado Doméstico e Trabalhador Avulso: Salário de Contribuição (R$) Alíquota progressiva para fins de recolhimento ao INSS Até R$ 1.621,00 7,5% De R$ 1.621,01 a R$ 2.902,84 9% De R$ 2.902,85 até R$ 4.354,27 12% De R$ 4.354,28 até R$ 8.475,55 14% 2. Para Contribuinte Individual, Facultativo e Microempreendedor Individual ". Reviewed. -/
theorem anchor_BrGlobal_Y2026_Social_salMin26_a25 : BrGlobal.Y2026.Social.salMin26 = 162100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_sp_doe_comunicado_sre15_2025_ufesp2026_20261128.txt (sha256 9f00a6429abdc97d, offset 923), in force: Comunicado SRE 15, de 22.12.2025 (DOE-SP; copied by A25 from exchange/law/BR + ARCHIVE_INDEX): UFESP for 1.1-31.12.2026 R$ 38,42: "o valor da UFESP, Unidade Fiscal do Estado de São Paulo, para o período de 1º de janeiro a 31 de dezembro de 2026 é de R$ 38,42". Reviewed. -/
theorem anchor_BrGlobal_Y2026_Property_ufesp2026Cents_a25 : BrGlobal.Y2026.Property.ufesp2026Cents = 3842 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_mg_resolucao_sef_5969_2025_ufemg2026_20261128.txt (sha256 52ce92f62dc7e10d, offset 2675), in force: Resolução SEF/MG nº 5.969, de 28.11.2025 (fazenda.mg.gov.br; copied by A25 from exchange/law/BR + ARCHIVE_INDEX) art. 1: Ufemg para o exercício de 2026 R$ 5,7899 (ten-thousandths of a real): "Art. 1º – O valor da Unidade Fiscal do Estado de Minas Gerais – Ufemg para o exercício de 2026 será de R$ 5,7899". Reviewed. -/
theorem anchor_BrGlobal_Y2026_Property_mgUfemg2026Ticks_a25 : BrGlobal.Y2026.Property.mgUfemg2026Ticks = 57899 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lei9430_1996_senado_compilacao_2026-09-29_20261127.txt (sha256 89e9e642365df99d, offset 70895), in force: Lei nº 9.430/1996, Compilação Monovigente CD/Senado atualizada 2026-09-29 (legis.senado.leg.br; copied by A25 from exchange/law/BR + ARCHIVE_INDEX) art. 61: multa de mora 0,33 % por dia: "serão acrescidos de multa de mora, calculada à taxa de trinta e três centésimos por cento, por dia de atraso". Reviewed. -/
theorem anchor_BrGlobal_Y2026_Req57_multaMoraDayBp_a25 : BrGlobal.Y2026.Req57SimplesSublimit.multaMoraDayBp = 33 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lei9430_1996_senado_compilacao_2026-09-29_20261127.txt (sha256 89e9e642365df99d, offset 54617), in force: Lei nº 9.430/1996, Compilação Monovigente CD/Senado atualizada 2026-09-29 (legis.senado.leg.br; copied by A25 from exchange/law/BR + ARCHIVE_INDEX) art. 44 I: 75 %: "Art. 44. Nos casos de lançamento de ofício, serão aplicadas as seguintes multas: (“Caput” do artigo com redação pela Lei nº 11.488, de 15/6/2007) I - de 75% (setenta e cinco por cento)". Reviewed. -/
theorem anchor_BrGlobal_Y2026_Req57_multaOficioBp_a25 : BrGlobal.Y2026.Req57SimplesSublimit.multaOficioBp = 75 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lei15270_2025_mj_20261127.txt (sha256 037f1f8255c520cb, offset 13626), in force: Lei nº 15.270, de 26.11.2025 (DOU 27.11.2025; bibliotecadigital.mj.gov.br; copied by A25 from exchange/law/BR + ARCHIVE_INDEX), Lei 9.250 art. 16-B § 1º: 34 % general, 40 % insurers and other LC 105 entities, 45 % banks (LC 105 art. 1 § 1º I): "A soma das alíquotas nominais a serem consideradas para fins do limite previsto no caput deste artigo correspondem a: I - 34% (trinta e quatro por cento), no caso de pagamento de lucros ou dividendos pelas pessoas jurídicas não alcançadas pelo disposto nos incisos II e III deste parágrafo; II - 40% (quarenta por cento), no caso de pagamento de lucros ou dividendos pelas pessoas jurídicas de seguro". Reviewed. -/
theorem anchor_BrGlobal_Cover_irpfmCapPct_a25 : BrGlobal.Cover.irpfmCapPct "bank" = 45 ∧ BrGlobal.Cover.irpfmCapPct "insuranceOrOtherFinancial" = 40 ∧ BrGlobal.Cover.irpfmCapPct "other" = 34 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_sp_doe_comunicado_sre15_2025_ufesp2026_20261128.txt (sha256 9f00a6429abdc97d, offset 980), in force: Comunicado SRE 15/2025 (DOE SP 23.12.2025): UFESP for 1.1-31.12.2026; condition: year >= 2026 selects it: modelled.: "para o período de 1º de janeiro a 31 de dezembro de 2026 é de R$ 38,42". Reviewed. -/
-- provenance: statute (Comunicado SRE 15/2025: 'R$ 38,42' = 3842 centavos for 2026)
theorem anchor_BrGlobal_Cover_ufesp_o6 : BrGlobal.Cover.ufesp 2026 = 3842 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_sp_lei10705-2000_art06_gl_20261213.md (sha256 52369fd00bf0a991, offset 1273), in force: Lei SP 10.705/2000 arts. 6, 16 (state of São Paulo), mirror brazil-law commit 608cfaf2, consolidated text in force 2026; UFESP 2026 R$ 38,42 (Comunicado SRE 15/2025). Conditions: 4 % rate: modelled; gift up to 2 500 UFESP: modelled; causa mortis exemptions (home 5 000, sole property 2 500, household goods 1 500, deposits 1 000 UFESP) with their family/sole-property conditions: input flags; 90-day 5 % discount (Decreto 46.655/2002): input flags.: "II - a transmissão por doação: (NR) a) cujo valor não ultrapassar 2.500 (duas mil e quinhentas) UFESPs". Reviewed. -/
-- provenance: statute (Lei SP 10.705/2000 art. 6 II a '2.500 (duas mil e quinhentas) UFESPs', art. 16 '4%'; hand value: 2500 x R$ 38,42 = R$ 96.050,00 = 9605000 centavos)
theorem anchor_BrGlobal_Cover_itcmdF_o6 : BrGlobal.Cover.itcmdSpBp = 400 ∧ BrGlobal.Cover.itcmdSpGiftUfesp = 2500 ∧ BrGlobal.Cover.itcmdSpGiftUfesp * BrGlobal.Cover.ufesp 2026 = 9605000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_sp_lei10705-2000_art06_gl_20261213.md (sha256 52369fd00bf0a991, offset 117), in force: Lei SP 10.705/2000 arts. 6, 16 (state of São Paulo), mirror brazil-law commit 608cfaf2, consolidated text in force 2026; UFESP 2026 R$ 38,42 (Comunicado SRE 15/2025). Conditions: 4 % rate: modelled; gift up to 2 500 UFESP: modelled; causa mortis exemptions (home 5 000, sole property 2 500, household goods 1 500, deposits 1 000 UFESP) with their family/sole-property conditions: input flags; 90-day 5 % discount (Decreto 46.655/2002): input flags.: "imóvel de residência, urbano ou rural, cujo valor não ultrapassar 5.000 (cinco mil) Unidades Fiscais do Estado de São Paulo - UFESPs". Reviewed. -/
-- provenance: statute (Lei SP 10.705/2000 art. 6 I a '5.000', I b '2.500', I c '1.500', I d '1.000', II a '2.500' UFESPs)
theorem anchor_BrGlobal_Y2026_Property_itcmdExempt26_o6 : BrGlobal.Y2026.Property.giftUfesp26 = 2500 ∧ BrGlobal.Y2026.Property.homeUfesp26 = 5000 ∧ BrGlobal.Y2026.Property.soleUfesp26 = 2500 ∧ BrGlobal.Y2026.Property.goodsUfesp26 = 1500 ∧ BrGlobal.Y2026.Property.depositsUfesp26 = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_sp_lei10705-2000_art16_gl_20261213.md (sha256 3aa64b73eb0d6166, offset 78), in force: Lei SP 10.705/2000 arts. 6, 16 (state of São Paulo), mirror brazil-law commit 608cfaf2, consolidated text in force 2026; UFESP 2026 R$ 38,42 (Comunicado SRE 15/2025). Conditions: 4 % rate: modelled; gift up to 2 500 UFESP: modelled; causa mortis exemptions (home 5 000, sole property 2 500, household goods 1 500, deposits 1 000 UFESP) with their family/sole-property conditions: input flags; 90-day 5 % discount (Decreto 46.655/2002): input flags.: "alíquota de 4% (quatro por cento)". Reviewed. -/
-- provenance: statute (Lei SP 10.705/2000 art. 16 '4% (quatro por cento)' = 400 bp)
theorem anchor_BrGlobal_Y2026_Property_due26_o6 : BrGlobal.Y2026.Property.itcmdRate26Bp = 400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_inss_tabela_contribuicao_2026_govbr_20261127.txt (sha256 add426f038a448d4, offset 19190), in force: gov.br INSS 2026 contribution table (from 1.1.2026; first band = minimum wage R$ 1.621,00). Condition: minimum wage feeds MEI contribution (5 %): modelled.: "Até R$ 1.621,00". Reviewed. -/
-- provenance: statute (INSS 2026 table: 'Até R$ 1.621,00' = 2026 minimum wage in reais)
theorem anchor_BrGlobal_HouseholdConcepts_rules26_o6 : BrGlobal.HouseholdConcepts.salMinReais26 = 1621 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lc123_2006_camara_normaatualizada_20261130.txt (sha256 ae49a6aa8ac85c14, offset 233270), in force: LC 123/2006 Anexo I (redação LC 155/2016, from 1.1.2018), Câmara norma atualizada held 30.11.2026, in force 2026. Conditions: bands, nominal rates, deductions, repartition: modelled.: "1 a Faixa Até 180.000,00 4,00% - 2 a Faixa De 180.000,01 a 360.000,00 7,30% 5.940,00 3 a Faixa De 360.000,01 a 720.000,00 9,50% 13.860,00 4 a Faixa De 720.000,01 a 1.800.000,00 10,70% 22.500,00 5 a Faixa De 1.800.000,01 a 3.600.000,00 14,30% 87.300,00 6 a Faixa De 3.600.000,01 a 4.800.000,00 19,00% 378.000,00". Reviewed. -/
-- provenance: statute (LC 123/2006 Anexo I bands 180.000/360.000/720.000/1.800.000/3.600.000/4.800.000, rates 4,00/7,30/9,50/10,70/14,30/19,00 %, deductions 0/5.940/13.860/22.500/87.300/378.000; 6a faixa repartição IRPJ 13,50 CSLL 10,00 Cofins 28,27 PIS 6,13 CPP 42,10 %)
theorem anchor_BrGlobal_SharedWiring_annex1Table_o6 : BrGlobal.SharedWiring.annex1Table.map (fun b => (b.upper, b.nominalBp, b.deduction)) = [(180000,400,0),(360000,730,5940),(720000,950,13860),(1800000,1070,22500),(3600000,1430,87300),(4800000,1900,378000)] ∧ (BrGlobal.SharedWiring.annex1Table.map (fun b => (b.irpjBp, b.csllBp, b.cofinsBp, b.pisBp, b.cppBp))).getLast? = some (1350,1000,2827,613,4210) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sp_lei6374_icms.txt (sha256 b3870d0e119a3624, offset 202250), in force: Lei SP 6.374/1989 art. 34 I (state of São Paulo; redação Lei 13.230/2008), in force 2026. Condition: internal operations default rate: modelled.: "I - 18% (dezoito por cento), nas operações ou prestações internas". Reviewed. -/
-- provenance: statute (Lei SP 6.374/1989 art. 34 I '18% (dezoito por cento)')
theorem anchor_BrGlobal_Y2026_Req57SimplesSublimit_defaultIcmsBp_o6 : BrGlobal.Y2026.Req57SimplesSublimit.defaultIcmsBp = 1800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lcp116.txt (sha256 b3979bad0e5ae41b, offset 15668), in force: LC 116/2003 art. 8 II (maximum ISS rate), in force 2026. Condition: default 5 % for services: modelled (municipal rate below max: not modelled).: "II – demais serviços, 5% (cinco por cento).". Reviewed. -/
-- provenance: statute (LC 116/2003 art. 8 II '5% (cinco por cento)')
theorem anchor_BrGlobal_Y2026_Req57SimplesSublimit_defaultIssBp_o6 : BrGlobal.Y2026.Req57SimplesSublimit.defaultIssBp = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lc214-2025_art149_gl_20261212.md (sha256 b0405a3c130e0170, offset 143), in force: LC 214/2025 art. 149, in force 2026. Condition: at least 4 doors: modelled.: "no mínimo, 4 (quatro) portas". Reviewed. -/
-- provenance: statute (LC 214/2025 art. 149 'no mínimo, 4 (quatro) portas')
theorem anchor_BrGlobal_Y2026_Req61IbsCbsVehicle_minDoors_o6 : BrGlobal.Y2026.Req61IbsCbsVehicle.minDoors = 4 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lc214-2025_art152_gl_20261213.md (sha256 5c72a4d64d34e86a, offset 179), in force: LC 214/2025 art. 152 I, in force 2026. Condition: interval >= 2 years: modelled.: "em intervalos não inferiores a 2 (dois) anos". Reviewed. -/
-- provenance: statute (LC 214/2025 art. 152 'não inferiores a 2 (dois) anos')
theorem anchor_BrGlobal_Y2026_Req61IbsCbsVehicle_taxiIntervalYears_o6 : BrGlobal.Y2026.Req61IbsCbsVehicle.taxiIntervalYears = 2 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lc214-2025_art152_gl_20261213.md (sha256 5c72a4d64d34e86a, offset 300), in force: LC 214/2025 art. 152 II, in force 2026. Condition: interval >= 3 years: modelled.: "em intervalos não inferiores a 3 (três) anos". Reviewed. -/
-- provenance: statute (LC 214/2025 art. 152 'não inferiores a 3 (três) anos')
theorem anchor_BrGlobal_Y2026_Req61IbsCbsVehicle_disabledIntervalYears_o6 : BrGlobal.Y2026.Req61IbsCbsVehicle.disabledIntervalYears = 3 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lei9249-1995_art10_gl_20261213.md (sha256 37a1057013ba78a0, offset 1528), in force: Lei 9.249/1995 art. 10 § 4 (Lei 15.270/2025, from 1.1.2026); the 2025 key keeps 0 %, the 2026 key wht26 maps dividends to 10 %. Conditions: 10 % on dividends abroad: modelled; § 5 transition exemption: input flags.: "remetidos ao exterior ficarão sujeitos à incidência do imposto de renda na fonte à alíquota de 10% (dez por cento)". Reviewed. -/
-- provenance: statute (Lei 9.249/1995 art. 10 § 4 '10% (dez por cento)'; checks the 2026 key wht26)
theorem anchor_BrGlobal_Corporate_wht_o6 : (BrGlobal.Y2026.Corporate.wht26.rules.filter (fun r => r.kind == .dividend)).map (·.rateBp) = [1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lei15270_2025_mj_20261127.txt (sha256 037f1f8255c520cb, offset 2443), in force: Lei 9.250/1995 art. 6º-A (Lei 15.270/2025), from 1.1.2026, 10 % rate in the same caput. Conditions: same payer, same month, above R$ 50 000: modelled; § 3 historical-profit exception: input flags.: "em montante superior a R$ 50.000,00 (cinquenta mil reais) em um mesmo mês fica sujeito à retenção na fonte". Reviewed. -/
-- provenance: statute (Lei 15.270/2025 art. 6º-A: 'superior a R$ 50.000,00', 10 %; hand values: 50 000 -> 0; 123 456,78 -> 12 345,67 (rounded down))
theorem anchor_BrGlobal_Cover_dividendMonthF_o6 : BrGlobal.Cover.dividendMonthLimit = 50000 ∧ BrGlobal.Cover.dividendMonthBp = 1000 ∧ BrGlobal.Cover.dividendMonthTax 12345678 = 1234567 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/br_lei9249-1995_art03_gl_20261212.md (sha256 ffbf8e5e894bfe02, offset 8), in force: Lei 9.249/1995 art. 3 caput and § 1, in force 2026 (presumed percentages 8 %/12 % art. 15, 20 in law/br_lei9249-1995_art15_gl_20261213.md). Conditions: 15 % + 10 % above R$ 20 000 x months: modelled; activity percentages: input.: "A alíquota do imposto de renda das pessoas jurídicas é de quinze por cento. § 1º A parcela do lucro real, presumido ou arbitrado, que exceder o valor resultante da multiplicação de R$ 20.000,00 (vinte mil reais) pelo número de meses do respectivo período de apuração, sujeita-se à incidência de adicional de imposto de renda à alíquota de dez por cento.". Reviewed. -/
-- provenance: statute (Lei 9.249/1995 art. 3 'quinze por cento', § 1 'dez por cento' above 'R$ 20.000,00' a month)
theorem anchor_BrGlobal_Cover_presumidoFVersion_o6 : BrGlobal.Cover.irpjBp = 1500 ∧ BrGlobal.Cover.irpjAdicionalBp = 1000 ∧ BrGlobal.Cover.presumedPct "commerce" = (800, 1200) := by decide
