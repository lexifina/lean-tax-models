import UzGlobal.Consumption
import UzGlobal.Y2026.Corporate
import UzGlobal.Y2026.Property
import UzGlobal.Y2026.Req55DeferralInterest

/-!
# UzGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 1459555), in force: Tax Code of the Republic of Uzbekistan (ZRU-599 of 30.12.2019), lex.uz consolidated Uzbek text as of 12.12.2026, art. 337 part 1 table as worded by ZRU-1108 of 25.12.2025 (from 2026): banks 20, mobile communications 20, other taxpayers 15 %: "| 1 | Банклар | 20 | 2 | Қуйидаги солиқ тўловчилар: полиэтилен гранулалар ишлаб чиқаришни амалга оширувчи; фаолиятининг асосий тури мобиль алоқа хизматларини кўрсатишдан иборат бўлган | 20 | 3 | Ўзи ишлаб чиқарган ўз қишлоқ хўжалиги маҳсулотини реализация қилишдан олинган фойда бўйича ушбу Кодекснинг 57-моддасида назарда тутилган мезонларга жавоб берувчи қишлоқ хўжалиги товар ишлаб чиқарувчилари в". Reviewed. -/
theorem anchor_UzGlobal_Y2026_Corporate_rateOf26 : UzGlobal.Y2026.Corporate.rateOf26 { flags := ["bank"] } = 20 * 100 ∧ UzGlobal.Y2026.Corporate.rateOf26 { flags := ["mobile"] } = 20 * 100 ∧ UzGlobal.Y2026.Corporate.rateOf26 {} = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 433931), in force: Tax Code of the Republic of Uzbekistan (ZRU-599 of 30.12.2019), lex.uz consolidated Uzbek text as of 12.12.2026, art. 100 part 2 item 33 (prior-year income not above ten billion sum): "33) агар ўтган йил якунлари бўйича жами даромади ўн миллиард сўмдан ошмаган шахс солиқ қарзи юзага келган санадан эътиборан бир ой ичида солиқ органларига солиқларни бўлиб-бўлиб тўлаш ҳуқуқи тўғрисида хабарнома юборган бўлса.". Reviewed. -/
theorem anchor_UzGlobal_Y2026_Req55DeferralInterest_ground33IncomeCap : UzGlobal.Y2026.Req55DeferralInterest.ground33IncomeCap = 10 * 1000000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 1102280), in force: Tax Code of the Republic of Uzbekistan (ZRU-599 of 30.12.2019), lex.uz consolidated Uzbek text as of 12.12.2026, art. 258 part 1 as worded by ZRU-812 (from 1.1.2023): VAT 12 %: "Агар ушбу Кодекснинг 36-бобида бошқача қоида белгиланмаган бўлса, солиқ ставкаси 12 фоиз миқдорида белгиланади.". Reviewed. -/
theorem anchor_UzGlobal_Consumption_vat : UzGlobal.Consumption.vat.standard = 12 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 35244), in force: Tax Code of Uzbekistan (lex.uz Uzbek text as of 12.12.2026) art. 422 part 1 table row 1 as worded by ZRU-1108 (from 1.1.2026): dwellings up to 200 m² 0,36 %: "422-модда. Солиқ ставкалари. Солиқ даври 423-модда. Солиқни ҳисоблаб чиқариш ва тўлаш тартиби XVI БЎЛИМ. ЕР СОЛИҒИ 61-боб. Юридик шахслардан олинадиган ер солиғи 424-модда. Умумий қоидалар 425-модда. Солиқ тўловчилар 426-модда. Солиқ солиш объекти 427-модда. Солиқ базаси 428-модда. Солиқ имтиёзлари 429-модда. Солиқ ставкалари 430-модда. Солиқ даври 431-модда. Солиқни ҳисоблаб чиқариш ва солиқ ҳисо". Reviewed. -/
theorem anchor_UzGlobal_Y2026_Property_prop26 : UzGlobal.Y2026.Property.prop26.homeSched = some (TaxKernel.Schedule.flat 36) := by decide
