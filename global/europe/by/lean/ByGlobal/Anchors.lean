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
