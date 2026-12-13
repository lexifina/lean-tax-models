import ByGlobal.Corporate
import ByGlobal.CxeConcepts
import ByGlobal.MF
import ByGlobal.X1Excise2
import ByGlobal.X1Gains0
import ByGlobal.Y2026.Other
import ByGlobal.Y2026.Pit.Basic

/-!
# ByGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 1235737), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text fetched 2026-12-11 (version in force for 2026) art. 214 p. 1.2: 25 % above 350 000: "Статья 214. Ставки подоходного налога с физических лиц 1. Ставки подоходного налога с физических лиц устанавливаются, если иное не определено настоящей статьей, в размере: 1.1. тринадцать (13) процентов; 1.2. двадцать пять (25) процентов в отношении: совокупности доходов, перечисленных в частях первой и второй пункта 82 статьи 199 настоящего Кодекса, начисленных за налоговый период в размере свыше". Reviewed. -/
theorem anchor_ByTax26_band25From26 : ByTax26.band25From26 = 350000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 1238280), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text fetched 2026-12-11 (version in force for 2026) art. 214 p. 1.3: 30 % above 600 000: "1.3. тридцать (30) процентов в отношении совокупности доходов, перечисленных в частях первой и второй пункта 82 статьи 199 настоящего Кодекса, если такие доходы начислены за налоговый период в размере свыше 600 000 белорусских рублей". Reviewed. -/
theorem anchor_ByTax26_band30From26 : ByTax26.band30From26 = 600000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 1238280), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text fetched 2026-12-11 (version in force for 2026) art. 214 p. 1.3: 30 %: "1.3. тридцать (30) процентов в отношении совокупности доходов, перечисленных в частях первой и второй пункта 82 статьи 199 настоящего Кодекса, если такие доходы начислены за налоговый период в размере свыше 600 000 белорусских рублей". Reviewed. -/
theorem anchor_ByTax26_rate30 : ByTax26.rate30 = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 1147822), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text fetched 2026-12-11 (version in force for 2026) art. 209 p. 1.1: 216 BYN a month when monthly income is at most 1 308: "1.1. в размере 216 белорусских рублей в месяц при получении дохода, подлежащего налогообложению, в сумме, не превышающей 1308 белорусских рублей в месяц;". Reviewed. -/
theorem anchor_ByTax26_stdMonth26 : ByTax26.stdMonth26 = 216 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 1147822), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text fetched 2026-12-11 (version in force for 2026) art. 209 p. 1.1: "1.1. в размере 216 белорусских рублей в месяц при получении дохода, подлежащего налогообложению, в сумме, не превышающей 1308 белорусских рублей в месяц;". Reviewed. -/
theorem anchor_ByTax26_stdLimit26 : ByTax26.stdLimit26 = 1308 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 1147976), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text fetched 2026-12-11 (version in force for 2026) art. 209 p. 1.2: 63 BYN per child: "1.2. в размере 63 белорусских рублей в месяц на ребенка до восемнадцати лет и (или) каждого иждивенца.". Reviewed. -/
theorem anchor_ByTax26_childMonth26 : ByTax26.childMonth26 = 63 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 1152090), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text fetched 2026-12-11 (version in force for 2026) art. 209 p. 1.3: 120 BYN per child for parents of two or more children: "Родителям (усыновителям, удочерителям), имеющим двух и более детей в возрасте до восемнадцати лет или детей-инвалидов в возрасте до восемнадцати лет, инвалидов с детства I группы, а также имеющим одного и более детей в возрасте до восемнадцати лет и детей-инвалидов в возрасте до восемнадцати лет, инвалидов с детства I группы, стандартный налоговый вычет предоставляется в размере 120 белорусских ру". Reviewed. -/
theorem anchor_ByTax26_childMonth2b26 : ByTax26.childMonth2b26 = 120 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 2229115), in force: Налоговый кодекс РБ (особенная часть), pravo.by text fetched 11.12.2026 (Закон № 127-З of 30.12.2025, from 1.1.2026): приложение 27 п. 2.1: passenger car of an individual 75 / 99 / 124 / 148 / 177 / 196 rubles to 1,5 / 1,75 / 2 / 2,25 / 2,5 / 3 t, 270 above (kg): "2. Для физического лица за: | | 2.1. легковой автомобиль, имеющий разрешенную максимальную массу: | | не более 1,5 тонны (а также за легковой автомобиль, в отношении которого отсутствует информация о разрешенной максимальной массе) | 75 | более 1,5 тонны, но не более 1,75 тонны | 99 | более 1,75 тонны, но не более 2 тонн | 124 | более 2 тонн, но не более 2,25 тонны | 148 | более 2,25 тонны, но не ". Reviewed. -/
theorem anchor_ByGlobal_Y2026_Other_p11byInd26 : [1500, 1501, 1750, 2000, 2250, 2500, 3000, 3001].map (TaxKernel.Global.QtyTable.amount ByGlobal.Y2026.Other.p11byInd26) = [75, 99, 99, 124, 148, 177, 196, 270] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 2228031), in force: Налоговый кодекс РБ (особенная часть), pravo.by text fetched 11.12.2026 (Закон № 127-З of 30.12.2025, from 1.1.2026): приложение 27 п. 1.1: passenger car of an organisation 196 / 253 / 309 rubles to 1 / 2 / 3 t, 393 above (kg): "1. Для организации и индивидуального предпринимателя за: | | 1.1. легковой автомобиль, имеющий разрешенную максимальную массу: | | не более 1 тонны | 196 | более 1 тонны, но не более 2 тонн | 253 | более 2 тонн, но не более 3 тонн | 309 | более 3 тонн | 393". Reviewed. -/
theorem anchor_ByGlobal_Y2026_Other_p11byOrg26 : [1000, 1001, 2000, 3000, 3001].map (TaxKernel.Global.QtyTable.amount ByGlobal.Y2026.Other.p11byOrg26) = [196, 253, 253, 309, 393] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 1235737), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text fetched 2026-12-11 (law/nk_osob_pravo_20261211.txt, saved by A8, not compared for these): art. 214 p. 1.1: 13 %: "Статья 214. Ставки подоходного налога с физических лиц 1. Ставки подоходного налога с физических лиц устанавливаются, если иное не определено настоящей статьей, в размере: 1.1. тринадцать (13) процентов;". Reviewed. -/
theorem anchor_ByTax26_rate_a21 : ByTax26.rate = 13 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 1235737), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text fetched 2026-12-11 (law/nk_osob_pravo_20261211.txt, saved by A8, not compared for these): art. 214 p. 1.2: 25 % (above 350 000 BYN in 2026; the 2026 path takes the band from band25From26): "Статья 214. Ставки подоходного налога с физических лиц 1. Ставки подоходного налога с физических лиц устанавливаются, если иное не определено настоящей статьей, в размере: 1.1. тринадцать (13) процентов; 1.2. двадцать пять (25) процентов в отношении:". Reviewed. -/
theorem anchor_ByTax26_highRate_a21 : ByTax26.highRate = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 857962), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text fetched 2026-12-11 (law/nk_osob_pravo_20261211.txt, saved by A8, not compared for these): art. 184 p. 1 part 2: 25 % where the tax base exceeds 25 000 000 BYN: "Статья 184. Ставки налога на прибыль 1. Ставка налога на прибыль устанавливается в размере двадцать (20) процентов, если иное не определено настоящей статьей и (или) Президентом Республики Беларусь. Ставка налога на прибыль устанавливается в размере двадцать пять (25) процентов для белорусской организации без учета филиалов, для каждого филиала белорусской организации, для каждого постоянного пред". Reviewed. -/
theorem anchor_ByGlobal_Corporate_citHigh_a21 : ByGlobal.Corporate.citHigh.sched = TaxKernel.Schedule.flat (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 857962), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text fetched 2026-12-11 (law/nk_osob_pravo_20261211.txt, saved by A8, not compared for these): art. 184 p. 1 part 2: threshold 25 000 000 BYN: "Статья 184. Ставки налога на прибыль 1. Ставка налога на прибыль устанавливается в размере двадцать (20) процентов, если иное не определено настоящей статьей и (или) Президентом Республики Беларусь. Ставка налога на прибыль устанавливается в размере двадцать пять (25) процентов для белорусской организации без учета филиалов, для каждого филиала белорусской организации, для каждого постоянного пред". Reviewed. -/
theorem anchor_ByGlobal_Corporate_citHighThreshold_a21 : ByGlobal.Corporate.citHighThreshold = 25000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 916398), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text fetched 2026-12-11 (law/nk_osob_pravo_20261211.txt, saved by A8, not compared for these): art. 192 p. 1.3 interest (art. 189 p. 1.2) 10 %, p. 1.4 dividends (189 p. 1.4) 25 %, p. 1.5 other income incl. royalties (189 p. 1.3) 15 %: "1.3. десять (10) процентов – по доходам, указанным в подпункте 1.2 пункта 1 статьи 189 настоящего Кодекса, за исключением доходов, указанных в абзацах втором–шестом подпункта 1.1 и абзаце третьем подпункта 1.2 настоящего пункта; 1.4. двадцать пять (25) процентов – по доходам, указанным в подпункте 1.4 пункта 1 статьи 189 настоящего Кодекса; 1.5. пятнадцать (15) процентов – по другим доходам, указа". Reviewed. -/
theorem anchor_ByGlobal_Corporate_wht_a21 : ByGlobal.Corporate.wht.rules.map (·.rateBp) = [10 * 100, 25 * 100, 15 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 689764), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text in force 2026 (copy 11.12.2026, law/nk_osob_pravo_20261211.txt); art. 172 п. 2.1: controlled debt from a founder holding at least 20 % ("не менее чем 20 процентами"); п. 2.4 "К = (Кз / Ск) – для ... подакцизные товары, К = (Кз / Ск) / 3 – для иных": "2.1. под контролируемой задолженностью белорусской организации понимается задолженность по работам (услугам) перед: учредителем (участником) белорусской организации, владеющим на последний день соответствующего налогового периода прямо и (или) косвенно не менее чем 20 процентами". Reviewed. -/
theorem anchor_O3_ByCtlDebt : ByGlobal.Corporate.byControlledDebtAddBack (ByGlobal.Corporate.ctlG 20 4444443 false) = 41152 ∧ ByGlobal.Corporate.byControlledDebtAddBack (ByGlobal.Corporate.ctlG 19 4444443 false) = 0 ∧ ByGlobal.Corporate.byControlledDebtAddBack (ByGlobal.Corporate.ctlG 55 1481481 true) = 41152 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 1235737), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text in force 2026 (copy 11.12.2026, law/nk_osob_pravo_20261211.txt); art. 214 п. 1.1 13 %, п. 1.2 25 % over 350 000 to 600 000, п. 1.3 30 % over 600 000 ("тридцать (30) процентов ... свыше 600 000 белорусских рублей"): "Статья 214. Ставки подоходного налога с физических лиц 1. Ставки подоходного налога с физических лиц устанавливаются, если иное не определено настоящей статьей, в размере: 1.1. тринадцать (13) процентов; 1.2. двадцать пять (25) процентов в отношении: совокупности доходов, перечисленных в частях первой и второй пункта 82 статьи 199 настоящего Кодекса, начисленных за налоговый период в размере свыше". Reviewed. -/
theorem anchor_O3_ByScaleStep : ByGlobal.MF.scaleStep 2026 0 1000000 0 = 228000 ∧ ByGlobal.MF.scaleStep 2026 0 350000 0 = 45500 ∧ ByGlobal.MF.scaleStep 2026 0 600000 0 = 108000 ∧ ByGlobal.MF.scaleStep 2026 0 350001 0 = 45500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 916741), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text in force 2026 (copy 11.12.2026, law/nk_osob_pravo_20261211.txt); art. 192 п. 1.5: 15 % on other income listed in art. 189 п. 1 (services of п. 1.12 included): "1.5. пятнадцать (15) процентов – по другим доходам". Reviewed. -/
theorem anchor_O3_ByP9 : (ByGlobal.Corporate.p9wht2.rules.map (·.rateBp)) = [1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 1235737), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text in force 2026 (copy 11.12.2026, law/nk_osob_pravo_20261211.txt); art. 214 п. 1.1: 13 %: "Статья 214. Ставки подоходного налога с физических лиц 1. Ставки подоходного налога с физических лиц устанавливаются, если иное не определено настоящей статьей, в размере: 1.1. тринадцать (13) процентов;". Reviewed. -/
theorem anchor_O3_ByP10 : (ByGlobal.Corporate.p10whti.rules.map (·.rateBp)) = [1300] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 1235737), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text in force 2026 (copy 11.12.2026, law/nk_osob_pravo_20261211.txt); art. 214 п. 1.1: 13 % on gains from securities and shares: "Статья 214. Ставки подоходного налога с физических лиц 1. Ставки подоходного налога с физических лиц устанавливаются, если иное не определено настоящей статьей, в размере: 1.1. тринадцать (13) процентов;". Reviewed. -/
theorem anchor_O3_ByGains26 : (ByGlobal.X1Gains0.classes26.map (fun c => c.rate.map (fun r => (r.bands.map (·.rateNum), r.rateDen)))) = [some ([13], 100), none, none, none] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 678216), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text in force 2026 (copy 11.12.2026, law/nk_osob_pravo_20261211.txt); art. 170 п. 2.3: R&D costs with coefficient up to 1,5 inclusive (extra 50 %): "могут быть отнесены в состав затрат по производству и реализации с применением повышающего коэффициента до 1,5 включительно". Reviewed. -/
theorem anchor_O3_ByCxe26 : (ByGlobal.CxeConcepts.params26.don |>.map (·.capProfitBp)) = some 1000 ∧ (ByGlobal.CxeConcepts.params26.rd |>.map (·.extra)) = some [((-1), 5000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 2079004), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text in force 2026 (copy 11.12.2026, law/nk_osob_pravo_20261211.txt); Приложение 1 к НК (ставки акцизов 2026): 2 26,27; 3 19,36; 4.1 0,26; 4.2 1,73; 5 1,52; 6.1 19,86; 6.2 34,76; 6.3 0,82; 7.2 0,54; 7.3 1,13; 7.4 0,54; 8.1 34,76; 9 0,50; 10.1.1/10.1.2 207,89 per kg; 10.2 381,11; 10.3 14,05 per piece; 10.4 200,25 per 1000; 10.5.1 133,94 and 10.5.2 175,09 per 1000 (315 rub); 10.6 133,94; 11 1,02 per ml (1020 per litre); 12 123,01; 13 11,24 per kg; 14, 15 3,24 per piece; 16.1 4201,95, 16.2 2608,00, 17.1 2035,55, 17.2 1610,01 per tonne: "16.1. не соответствующий классу 5 | | 1 тонна | 4201,95 | 16.2. класса 5 | | » | 2608,00 | 17. Дизельное топливо****: | из 2710 | | | 17.1. не соответствующее классу 5 | | » | 2035,55 | 17.2. класса 5 | | » | 1610,01". Reviewed. -/
theorem anchor_O3_ByExc26 : (ByGlobal.X1Excise2.rules26.map (fun r => (r.perUnitNum, r.perUnitDen, r.perKgNum, r.perKgDen))) = [(2627,100,0,1),(869,25,0,1),(993,50,0,1),(869,25,0,1),(484,25,0,1),(13,50,0,1),(173,100,0,1),(38,25,0,1),(41,50,0,1),(27,50,0,1),(113,100,0,1),(27,50,0,1),(1,2,0,1),(0,1,20789,100),(0,1,20789,100),(0,1,38111,100),(281,20,0,1),(801,4000,0,1),(6697,50000,0,1),(17509,100000,0,1),(6697,50000,0,1),(1020,1,0,1),(0,1,12301,100),(0,1,281,25),(81,25,0,1),(81,25,0,1),(0,1,84039,20000),(0,1,326,125),(0,1,40711,20000),(0,1,161001,100000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_osob_pravo_20261211.txt (sha256 b65ad3d17b268972, offset 1242089), in force: Налоговый кодекс Республики Беларусь (Особенная часть), pravo.by text in force 2026 (copy 11.12.2026) art. 214 p. 3: 20 % on the income of individual entrepreneurs: "3. Ставка подоходного налога с физических лиц устанавливается в размере двадцати (20) процентов в отношении доходов, получаемых индивидуальными предпринимателями". Reviewed.C. -/
theorem anchor_O3C_ByTax26_ipRate : ByTax26.ipRate = 20 * 100 := by decide
