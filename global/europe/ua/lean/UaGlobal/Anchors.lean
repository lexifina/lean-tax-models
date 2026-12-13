import UaGlobal.Consumption
import UaGlobal.Corporate
import UaGlobal.Social
import UaGlobal.Y2026.Other
import UaGlobal.Y2026.Pit.Basic

/-!
# UaGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ua_budget2026_4695_20261211.txt (sha256 7e24bea84264274c, offset 7555), in force: Закон № 4695-IX «Про Державний бюджет України на 2026 рік» (edition 24.06.2026, zakon.rada.gov.ua/laws/show/4695-20, fetched from the laptop) ст. 8: мінімальна заробітна плата 8647 гривень from 1.1.2026; times the 375 minimum wages of ПКУ п. 267.2.1 (Податковий кодекс України, Rada official edition of 17.09.2026 (law/ptk_wb20261012, an archived copy of zakon.rada.gov.ua/laws/show/2755-17/print)): "Стаття 8. Установити з 1 січня 2026 року мінімальну заробітну плату: у місячному розмірі - 8647 гривень;". Reviewed. -/
theorem anchor_UaGlobal_Y2026_Other_thr26 : UaGlobal.Y2026.Other.thr26 = 375 * 8647 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ptk_wb20261012.txt (sha256 cdd6a6bd93479fe0, offset 2650974), in force: Податковий кодекс України, Rada official edition of 17.09.2026 (law/ptk_wb20261012, an archived copy of zakon.rada.gov.ua/laws/show/2755-17/print) п. 267.4: 25 000 гривень a year per car (п. 267.2.1: at most five years old, above 375 minimum wages, the threshold anchored on thr26): "267.4. Ставка податку встановлюється з розрахунку на календарний рік у розмірі 25 000 гривень". Reviewed. -/
theorem anchor_UaGlobal_Y2026_Other_p11uaVeh26 : (UaGlobal.Y2026.Other.p11uaVeh26.map (·.fixed)).getD 2 0 = 25000 ∧ UaGlobal.Y2026.Other.p11uaVeh26.length = 3 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ptk_wb20261012.txt (sha256 cdd6a6bd93479fe0, offset 1957496), in force: Податковий кодекс України, Rada official edition of 17.09.2026 (law/ptk_wb20261012, an archived copy of zakon.rada.gov.ua/laws/show/2755-17/print) п. 193.1 а) 20 %, в) 7 % (medicines); the registration threshold 1 000 000 (п. 181.1) not anchored: "193.1. Ставки податку встановлюються від бази оподаткування в таких розмірах: а) 20 відсотків; {Підпункт "а" пункту 193.1 статті 193 із змінами, внесеними згідно із Законом № 1166-VII від 27.03.2014 } б) 0 відсотків; в) 7 відсотків". Reviewed. -/
theorem anchor_UaGlobal_Consumption_vat : UaGlobal.Consumption.vat.standard = 20 * 100 ∧ UaGlobal.Consumption.vat.superReduced = 7 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ptk_wb20261012.txt (sha256 cdd6a6bd93479fe0, offset 1354746), in force: Податковий кодекс України, Rada official edition of 17.09.2026 (law/ptk_wb20261012, an archived copy of zakon.rada.gov.ua/laws/show/2755-17/print) п. 136.1: 18 %: "136.1. Базова (основна) ставка податку становить 18 відсотків.". Reviewed. -/
theorem anchor_UaGlobal_Corporate_cit : UaGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (18 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ptk_wb20261012.txt (sha256 cdd6a6bd93479fe0, offset 1463705), in force: Податковий кодекс України, Rada official edition of 17.09.2026 (law/ptk_wb20261012, an archived copy of zakon.rada.gov.ua/laws/show/2755-17/print) п. 141.4.2: 15 % on Ukrainian-source income paid to a non-resident (dividends, interest, royalties): "141.4.2. Резидент, у тому числі фізична особа - підприємець, фізична особа, яка провадить незалежну професійну діяльність, або суб’єкт господарювання (юридична особа чи фізична особа - підприємець), який обрав спрощену систему оподаткування, або інший нерезидент, який провадить господарську діяльність через постійне представництво на території України, які здійснюють на користь нерезидента або упо". Reviewed. -/
theorem anchor_UaGlobal_Corporate_wht : UaGlobal.Corporate.wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } = 15 * 100000 / 100 ∧ UaGlobal.Corporate.wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } = 15 * 100000 / 100 ∧ UaGlobal.Corporate.wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } = 15 * 100000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ptk_wb20261012.txt (sha256 cdd6a6bd93479fe0, offset 1463705), in force: Податковий кодекс України, Rada official edition of 17.09.2026 (law/ptk_wb20261012, an archived copy of zakon.rada.gov.ua/laws/show/2755-17/print) п. 141.4.2: 15 % (services income of a non-resident): "141.4.2. Резидент, у тому числі фізична особа - підприємець, фізична особа, яка провадить незалежну професійну діяльність, або суб’єкт господарювання (юридична особа чи фізична особа - підприємець), який обрав спрощену систему оподаткування, або інший нерезидент, який провадить господарську діяльність через постійне представництво на території України, які здійснюють на користь нерезидента або упо". Reviewed. -/
theorem anchor_UaGlobal_Corporate_p8wht2 : UaGlobal.Corporate.p8wht2.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } = 15 * 100000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ua_budget2026_4695_20261211.txt (sha256 7e24bea84264274c, offset 57853), in force: Закон № 4695-IX «Про Державний бюджет України на 2026 рік» (edition 24.06.2026, zakon.rada.gov.ua/laws/show/4695-20, fetched from the laptop) ст. 32 (twenty minimum wages from 1.1.2026, suspending the 15 of Закон 2464-VI ст. 1 п. 4) and ст. 8 (8647 гривень): "Стаття 32. Установити, що у 2026 році розмір максимальної величини бази нарахування єдиного внеску на загальнообов’язкове державне соціальне страхування (максимальної суми доходу застрахованої особи на місяць, на яку нараховується єдиний внесок на загальнообов’язкове державне соціальне страхування, визначеної Законом України "Про збір та облік єдиного внеску на загальнообов’язкове державне соціаль". Reviewed. -/
theorem anchor_UaGlobal_Social_monthlyCeiling : UaGlobal.Social.monthlyCeiling 2026 = 20 * 8647 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ua_esv2464_20261211.txt (sha256 cbb73e6816e51852, offset 55928), in force: Закон 2464-VI ст. 8 ч. 5 (Rada edition 26.01.2026, zakon.rada.gov.ua/laws/show/2464-17, fetched from the laptop): 22 відсотки; ceiling 12 x monthlyCeiling (anchored): "5. Єдиний внесок для платників, зазначених у статті 4 цього Закону, встановлюється у розмірі 22 відсотки". Reviewed. -/
theorem anchor_UaGlobal_Social_c0 : ((UaGlobal.Social.c0 2026).sched) = TaxKernel.Schedule.flat (22 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ua_zakon_4695-ix_derzhbiudzhet_2026_rada_20261012.txt (sha256 ead36874bbbf91b5, offset 11372), in force: Закон України № 4695-IX "Про Державний бюджет України на 2026 рік" (zakon.rada.gov.ua, edition of 24.06.2026, copy held 12.10.2026; copied by A25 from exchange/law/UA + ARCHIVE_INDEX) ст. 7: прожитковий мінімум для працездатних осіб 3328 грн: "Стаття 7. Установити з 1 січня 2026 року прожитковий мінімум на одну особу в розрахунку на місяць у розмірі 3209 гривень, а для основних соціальних і демографічних груп населення: дітей віком до 6 років - 2817 гривень; дітей віком від 6 до 18 років - 3512 гривень; працездатних осіб - 3328 гривень". Reviewed. -/
theorem anchor_UaTax26_pmAble_a25 : UaTax26.pmAble = 3328 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ua_zakon_4695-ix_derzhbiudzhet_2026_rada_20261012.txt (sha256 ead36874bbbf91b5, offset 62591), in force: Закон України № 4695-IX "Про Державний бюджет України на 2026 рік" (zakon.rada.gov.ua, edition of 24.06.2026, copy held 12.10.2026; copied by A25 from exchange/law/UA + ARCHIVE_INDEX) ст. 32 (twenty minimum wages) with ст. 8 (мінімальна заробітна плата у місячному розмірі 8647 гривень): "Стаття 32. Установити, що у 2026 році розмір максимальної величини бази нарахування єдиного внеску на загальнообов’язкове державне соціальне страхування (максимальної суми доходу застрахованої особи на місяць, на яку нараховується єдиний внесок на загальнообов’язкове державне соціальне страхування, визначеної Законом України "Про збір та облік єдиного внеску на загальнообов’язкове державне соціаль". Reviewed. -/
theorem anchor_UaTax26_esvMonthlyMax_a25 : UaTax26.esvMonthlyMax = 20 * 8647 := by decide
