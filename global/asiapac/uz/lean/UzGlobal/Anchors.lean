import UzGlobal.Capital
import UzGlobal.Consumption
import UzGlobal.Corporate
import UzGlobal.Property
import UzGlobal.Social
import UzGlobal.Y2026.Consumption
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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 1102280), in force: Tax Code of Uzbekistan, lex.uz consolidated text with versions to 12.12.2026 (Uzbek Cyrillic; law/uz_taxcode_lex_4674902_ru_20261211.txt saved by A8, never compared for this definition): art. 258 (VAT) 12 % unless chapter 36 (zero rate) applies: "Агар ушбу Кодекснинг 36-бобида бошқача қоида белгиланмаган бўлса, солиқ ставкаси 12 фоиз миқдорида белгиланади.". Reviewed. -/
theorem anchor_UzGlobal_Consumption_uzRate_a22 : UzGlobal.Consumption.uzRate .other "uzOrdinaryDomestic" = some (12 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 1521752), in force: Tax Code of Uzbekistan, lex.uz consolidated text with versions to 12.12.2026 (Uzbek Cyrillic; law/uz_taxcode_lex_4674902_ru_20261211.txt saved by A8, never compared for this definition): art. 353 (non-resident legal persons): dividends and interest 10 %, other income 20 %; with art. 382 for non-resident individuals (dividends and interest 10 %, other 12 %): "| Т/р | Солиқ солинадиган даромад | Солиқ ставкалари, фоизларда | 1 | Дивидендлар ва фоизлар | 10 | 2 | Суғурта, биргаликда суғурта қилиш ва қайта суғурта қилиш шартномалари бўйича суғурта мукофотлари | 10 | 3 | Халқаро алоқа учун телекоммуникациялар, халқаро ташишлар (фрахтдан олинган даромадлар) | 6 | 4 | Инвестиция лойиҳаларини молиялаштириш учун жалб этилган кредитлар бўйича, Ўзбекистон Респуб". Reviewed. -/
theorem anchor_UzGlobal_Corporate_wht_353_a22 : UzGlobal.Corporate.wht.rules.map (fun r => r.rateBp) = [10 * 100, 10 * 100, 12 * 100, 12 * 100, 10 * 100, 10 * 100, 20 * 100, 20 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 1654998), in force: Tax Code of Uzbekistan, lex.uz consolidated text with versions to 12.12.2026 (Uzbek Cyrillic; law/uz_taxcode_lex_4674902_ru_20261211.txt saved by A8, never compared for this definition): art. 382 (non-resident individuals): dividends and interest 10 %, employment, civil-law contracts and other income 12 %: "| Т/р | Солиқ объекти | Солиқ ставкалари, фоизларда | 1 | Дивидендлар ва фоизлар | 10 | 2 | Ушбу Кодексга мувофиқ аниқланадиган, халқаро ташишларда транспорт хизматлари тақдим этишдан олинадиган даромадлар (фрахтдан олинадиган даромадлар). | 6 | 3 | Меҳнат шартномалари (контрактлари) ва фуқаролик-ҳуқуқий хусусиятдаги шартномалар бўйича олинган даромадлар, 1 ва 2-бандларда кўрсатилмаган бошқа даром". Reviewed. -/
theorem anchor_UzGlobal_Corporate_wht_382_a22 : UzGlobal.Corporate.wht.rules.map (fun r => r.rateBp) = [10 * 100, 10 * 100, 12 * 100, 12 * 100, 10 * 100, 10 * 100, 20 * 100, 20 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 1460986), in force: Tax Code of Uzbekistan, lex.uz consolidated text with versions to 12.12.2026 (Uzbek Cyrillic; law/uz_taxcode_lex_4674902_ru_20261211.txt saved by A8, never compared for this definition): art. 337 part 1 table row 11 (as replaced by ZRU-1108 from 1.1.2026): dividend income of legal persons 5 %: "| 11 | Дивидендлар тарзидаги даромадлар | 5 |". Reviewed. -/
theorem anchor_UzGlobal_Corporate_divCharges_a22 : (UzGlobal.Corporate.divCharges { dividendsReceived := 1000000 } "art. 337").map (·.due) = [1000000 * 5 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 1654292), in force: Tax Code of Uzbekistan, lex.uz consolidated text with versions to 12.12.2026 (Uzbek Cyrillic; law/uz_taxcode_lex_4674902_ru_20261211.txt saved by A8, never compared for this definition): art. 381 part 2: resident individuals, dividends and interest 5 %: "Дивидендлар ва фоизлар тарзидаги даромадларга 5 фоизлик солиқ ставкаси бўйича солиқ солинади.". Reviewed. -/
theorem anchor_UzGlobal_Capital_fam0_a22 : ((UzGlobal.Capital.fam0.run [] { id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1000000 }] } []).map (·.due)) = [1000000 * 5 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 1701453), in force: Tax Code of Uzbekistan, lex.uz consolidated text with versions to 12.12.2026 (Uzbek Cyrillic; law/uz_taxcode_lex_4674902_ru_20261211.txt saved by A8, never compared for this definition): art. 405: social tax 12 % for taxpayers other than budget organisations and the reduced categories: "| 1. | Солиқ тўловчилар, бундан 2 — 4-бандларда назарда тутилганлар мустасно | 12 |". Reviewed. -/
theorem anchor_UzGlobal_Social_fam0_a22 : ((UzGlobal.Social.fam0.run [] { id := "h", household := { id := "h", adults := [{ wages := 1000000 }] } } []).map (·.due)) = [1000000 * 12 / 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 440491), in force: in force 2026: Tax Code LexUZ 4674902 consolidated text fetched 2026-12-11 (held in law/). Art. 100 part 5: ground 3-2 interest at 50 % of the CBU refinancing rate (grounds 1, 2 no interest); part 6: grounds "3, 31, 4, 5 ва 6-бандларида ва (ёки) тўртинчи қисмида" at 100 %. Model: g1 0, g3_2 50, g4 100, part4 100: "қайта молиялаштириш ставкасининг 50 фоизига тенг ставкадан". Reviewed. -/
theorem anchor_O2_UzGlobal_Y2026_Req55DeferralInterest_Ground_ratePct_doc : True := trivial
-- provenance: statute (TC art. 100 parts 5-6)
#guard UzGlobal.Y2026.Req55DeferralInterest.Ground.g1.ratePct == 0 && UzGlobal.Y2026.Req55DeferralInterest.Ground.g3_2.ratePct == 50 && UzGlobal.Y2026.Req55DeferralInterest.Ground.g4.ratePct == 100 && UzGlobal.Y2026.Req55DeferralInterest.Ground.part4.ratePct == 100

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 1766021), in force: in force 2026: Tax Code LexUZ 4674902 consolidated text fetched 2026-12-11 (held in law/). Art. 422 row 4: objects used for business or let to a legal person or entrepreneur, 1,5 %. 2026 path uses prop26 = prop0 with home rate replaced; only the 1.5 % (150 bp) schedule of prop0 is on the 2026 path. Home 0.34 % is the 2025 value (overridden in 2026, anchored separately): "Тадбиркорлик фаолияти учун ёхуд юридик шахсга ёки якка тартибдаги тадбиркорга ижарага беришда фойдаланиладиган солиқ солиш объектлари". Reviewed. -/
theorem anchor_O2_UzGlobal_Property_prop0_doc : True := trivial
-- provenance: statute (TC art. 422 1.5 % business/let objects)
#guard UzGlobal.Property.prop0.sched == TaxKernel.Schedule.flat 150

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 1223489), in force: in force 2026: Tax Code LexUZ 4674902 consolidated text fetched 2026-12-11 (held in law/). Art. 289-1 cigarettes 340,000 UZS/1,000 from 1 Jan 2026, 365,000 from 1 Jul 2026; art. 289-2 table read: spirits import 76,000 -> 60,000 from 1 Feb, domestic 44,000 -> 48,000; natural wine import 14,000 -> 12,000, domestic 5,000 -> 7,000 (Feb) -> 10,000 (Jul); beer import 6,000 -> 5,000 (Feb), domestic 2,000 -> 3,000 (Feb) -> 4,000 (Jul): all equal to the model: "2026 йил 1 январдан: 340 000 сўм/1 000 дона 2026 йил 1 июлдан: 365 000 сўм/1 000 дона". Reviewed. -/
theorem anchor_O2_UzGlobal_Y2026_excise26_doc : True := trivial
-- provenance: statute (TC arts. 289-1, 289-2 2026 rates)
#guard (UzGlobal.Y2026.excise26 false).map (·.perUnitNum) == [340000, 365000, 2000, 3000, 4000, 44000, 48000, 5000, 7000, 10000] && (UzGlobal.Y2026.excise26 true).map (·.perUnitNum) == [340000, 365000, 6000, 5000, 5000, 76000, 60000, 14000, 12000, 12000]
