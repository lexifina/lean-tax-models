import RuGlobal.CigarCount
import RuGlobal.Corporate
import RuGlobal.DieselMass
import RuGlobal.F2Property9
import RuGlobal.G3Gains0
import RuGlobal.NonResident
import RuGlobal.PetrolMass
import RuGlobal.SocialReligious2026
import RuGlobal.VatSpecial
import RuGlobal.Y2026.Consumption

/-!
# RuGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_st164_russia-law_9318c2cd.md (sha256 ec147972397ec5d0, offset 49315), in force: НК РФ (lexifina/russia-law @9318c2cd, current text incl. 425-ФЗ of 28.11.2025); in force 2026 (ст. 164): "3. Налогообложение производится по налоговой ставке 22 процента в случаях, не указанных в пунктах 1, 2 и 4 настоящей статьи.". Reviewed. -/
theorem anchor_RuGlobal_Y2026_Consumption_vat26_o8 : RuGlobal.Y2026.Consumption.vat26.standard = 2200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_st193_russia-law_9318c2cd.md (sha256 1e0eb345413b0426, offset 15057), in force: НК РФ (lexifina/russia-law @9318c2cd, current text incl. 425-ФЗ of 28.11.2025); in force 2026 (ст. 193): "23) сигареты, папиросы: с 1 января по 31 декабря 2026 года включительно - 3278 рублей за 1000 штук". Reviewed. -/
theorem anchor_RuGlobal_Y2026_Consumption_exciseRules26_o8 : RuGlobal.Y2026.Consumption.exciseRules26.map (·.perUnitNum) = [824, 148, 33, 62, 3278] ∧ (RuGlobal.Y2026.Consumption.exciseRules26[4]!).minNum = 4452 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_st193_russia-law_9318c2cd.md (sha256 1e0eb345413b0426, offset 12778), in force: НК РФ (lexifina/russia-law @9318c2cd, current text incl. 425-ФЗ of 28.11.2025); in force 2026 (ст. 193): "16) игристые вина, включая российское шампанское: с 1 января по 31 декабря 2026 года включительно - 160 рублей за 1 литр". Reviewed. -/
theorem anchor_RuGlobal_Y2026_Consumption_sparklingRule26_o8 : RuGlobal.Y2026.Consumption.sparklingRule26.perUnitNum = 160 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_st193_russia-law_9318c2cd.md (sha256 1e0eb345413b0426, offset 12268), in force: НК РФ (lexifina/russia-law @9318c2cd, current text incl. 425-ФЗ of 28.11.2025); in force 2026 (ст. 193): "14.1) крепленое (ликерное) вино, крепленое вино наливом: с 1 января по 31 декабря 2026 года включительно - 165 рублей за 1 литр". Reviewed. -/
theorem anchor_RuGlobal_Y2026_Consumption_fortifiedRule26_o8 : RuGlobal.Y2026.Consumption.fortifiedRule26.perUnitNum = 165 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_st193_russia-law_9318c2cd.md (sha256 1e0eb345413b0426, offset 14561), in force: НК РФ (lexifina/russia-law @9318c2cd, current text incl. 425-ФЗ of 28.11.2025); in force 2026 (ст. 193): "21) сигары: с 1 января по 31 декабря 2026 года включительно - 351 рубль за 1 штуку". Reviewed. -/
theorem anchor_RuGlobal_CigarCount_rate_o8 : RuGlobal.CigarCount.rate 2026 1 = 351 ∧ RuGlobal.CigarCount.rate 2026 2 = 4992 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_st284_russia-law_9318c2cd.md (sha256 23b5e688d1816aff, offset 31), in force: НК РФ (lexifina/russia-law @9318c2cd, current text incl. 425-ФЗ of 28.11.2025); in force 2026 (ст. 284): "1. Налоговая ставка устанавливается в размере 25 процентов, если иное не установлено настоящей статьей.". Reviewed. -/
theorem anchor_RuGlobal_Corporate_cit_o8 : RuGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_st284_russia-law_9318c2cd.md (sha256 23b5e688d1816aff, offset 64611), in force: НК РФ (lexifina/russia-law @9318c2cd, current text incl. 425-ФЗ of 28.11.2025); in force 2026 (ст. 284): "3) 15 процентов - по доходам, полученным иностранной организацией в виде дивидендов по акциям российских организаций". Reviewed. -/
theorem anchor_RuGlobal_Corporate_p8wht_o8 : RuGlobal.Corporate.p8wht.rules.map (·.rateBp) = [1500, 2500, 2500, 1500, 0, 1500, 3000, 3000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_st193_russia-law_9318c2cd.md (sha256 1e0eb345413b0426, offset 19409), in force: НК РФ (lexifina/russia-law @9318c2cd, current text incl. 425-ФЗ of 28.11.2025); in force 2026 (ст. 193): "37) дизельное топливо: с 1 января по 31 декабря 2026 года включительно - 12 738 рублей за 1 тонну". Reviewed. -/
theorem anchor_RuGlobal_DieselMass_rate_o8 : RuGlobal.DieselMass.rate 2026 = 12738 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_st333.33_russia-law_9318c2cd.md (sha256 80c9530bc1fb8ca7, offset 7502), in force: НК РФ (lexifina/russia-law @9318c2cd, current text incl. 425-ФЗ of 28.11.2025); in force 2026 (ст. 333.33): "не превышает 20 000 000 рублей, - 4000 рублей;". Reviewed. -/
theorem anchor_RuGlobal_F2Property9_transfers26_o8 : RuGlobal.F2Property9.transfers26.map (fun t => (t.rate.bands.map (fun b => (b.upTo, b.rateNum, b.fixed)), t.rate.rateDen)) = [([(-1, 0, 4000)], 1), ([(2500000000, 1, 0), (-1, 0, 0)], 5000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_st217.1_russia-law_9318c2cd.md (sha256 b6cfad2b276a612f, offset 17456), in force: НК РФ (lexifina/russia-law @9318c2cd, current text incl. 425-ФЗ of 28.11.2025); in force 2026 (ст. 217.1): "В случаях, не указанных в пункте 3 настоящей статьи, минимальный предельный срок владения объектом недвижимого имущества составляет пять лет". Reviewed. -/
theorem anchor_RuGlobal_G3Gains0_classes26_o8 : (RuGlobal.G3Gains0.classes26.take 2).map (·.heldMore) = [36, 60] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_st224_russia-law_9318c2cd.md (sha256 112bbe3e00d292ad, offset 4356), in force: НК РФ (lexifina/russia-law @9318c2cd, current text incl. 425-ФЗ of 28.11.2025); in force 2026 (ст. 224): "3. Налоговая ставка устанавливается в размере 30 процентов в отношении всех доходов, получаемых физическими лицами, не являющимися налоговыми резидентами Российской Федерации". Reviewed. -/
theorem anchor_RuGlobal_NonResident_flat30_o8 : RuGlobal.NonResident.flat30 = TaxKernel.Schedule.ofList [(0, 3000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_st224_russia-law_9318c2cd.md (sha256 112bbe3e00d292ad, offset 4568), in force: НК РФ (lexifina/russia-law @9318c2cd, current text incl. 425-ФЗ of 28.11.2025); in force 2026 (ст. 224): "в виде дивидендов от долевого участия в деятельности российских организаций и выплат, не связанных с выкупом цифровых финансовых активов, в случае, если решением о выпуске этих цифровых финансовых активов предусмотрена выплата дохода в сумме, равной сумме дивидендов, полученных лицом, выпустившим эти цифровые финансовые активы, в отношении которых налоговая ставка устанавливается в размере 15 проц". Reviewed. -/
theorem anchor_RuGlobal_NonResident_flat15_o8 : RuGlobal.NonResident.flat15 = TaxKernel.Schedule.ofList [(0, 1500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_st193_russia-law_9318c2cd.md (sha256 1e0eb345413b0426, offset 19147), in force: НК РФ (lexifina/russia-law @9318c2cd, current text incl. 425-ФЗ of 28.11.2025); in force 2026 (ст. 193): "36) автомобильный бензин класса 5: с 1 января по 31 декабря 2026 года включительно - 17 959 рублей за 1 тонну". Reviewed. -/
theorem anchor_RuGlobal_PetrolMass_rate_o8 : RuGlobal.PetrolMass.rate 2026 "class5" = 17959 ∧ RuGlobal.PetrolMass.rate 2026 "otherThanClass5" = 18411 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_st427_russia-law_9318c2cd.md (sha256 a3d27840e968a342, offset 30796), in force: НК РФ (lexifina/russia-law @9318c2cd, current text incl. 425-ФЗ of 28.11.2025); in force 2026 (ст. 427): "в течение 2025 - 2036 годов применяются единый пониженный тариф страховых взносов в размере 0,0 процента свыше единой предельной величины базы для исчисления страховых взносов и единый пониженный тариф страховых взносов в размере 7,6 процента в пределах". Reviewed. -/
theorem anchor_RuGlobal_SocialReligious2026_tariff_o8 : RuGlobal.SocialReligious2026.tariff.sched = ⟨[⟨0, 760⟩]⟩ := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nk_st145_russia-law_9318c2cd.md (sha256 d912be079d3bb55b, offset 2487), in force: НК РФ (lexifina/russia-law @9318c2cd, current text incl. 425-ФЗ of 28.11.2025); in force 2026 (ст. 145): "не превысила в совокупности: 20 миллионов рублей за 2025 - 2028 годы, 15 миллионов рублей за 2029 год". Reviewed. -/
theorem anchor_RuGlobal_VatSpecial_exemptionLimit_o8 : RuGlobal.VatSpecial.exemptionLimit 2026 = 20000000 := by decide
