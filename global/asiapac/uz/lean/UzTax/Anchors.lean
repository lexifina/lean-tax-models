import UzTax.Basic

/-!
# UzTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 1654017), in force: Tax Code of the Republic of Uzbekistan (ZRU-599 of 30.12.2019), lex.uz consolidated Uzbek text as of 12.12.2026, art. 381 part 1 (resident individuals 12 %): "Ўзбекистон Республикаси резиденти бўлган жисмоний шахснинг даромадларига, агар ушбу модданинг иккинчи қисмида бошқа қоида назарда тутилмаган бўлса, 12 фоизлик солиқ ставкаси бўйича солиқ солинади.". Reviewed. -/
theorem anchor_UzTax_rate : UzTax.rate = 12 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 1654292), in force: Tax Code of the Republic of Uzbekistan (ZRU-599 of 30.12.2019), lex.uz consolidated Uzbek text as of 12.12.2026, art. 381 part 2 (dividends and interest 5 %): "Дивидендлар ва фоизлар тарзидаги даромадларга 5 фоизлик солиқ ставкаси бўйича солиқ солинади.". Reviewed. -/
theorem anchor_UzTax_divIntRate : UzTax.divIntRate = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 1461030), in force: Tax Code of Uzbekistan, lex.uz consolidated text with versions to 12.12.2026 (Uzbek Cyrillic; law/uz_taxcode_lex_4674902_ru_20261211.txt saved by A8, never compared for this definition): art. 337 part 1 table row 12 (ZRU-1108, from 1.1.2026): other taxpayers 15 %: "| 12 | Қолган солиқ тўловчилар, бундан 1 — 11-бандларда кўрсатилганлар мустасно | 15". Reviewed. -/
theorem anchor_UzTax_seProfitTaxRate26_a22 : UzTax.seProfitTaxRate26 = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lex_7553336_mrot_ru.html (sha256 3a7197dfd3e0d4f6, offset 32755), in force: in force 1 Jan - 31 Aug 2026: Presidential Decree UP-91 sets the minimum wage at 1,271,000 UZS per month; Tax Code art. 380 exempts "ҳар бир ой учун меҳнатга ҳақ тўлашнинг энг кам миқдорининг 1,41 баравари". 1.41 * 1,271,000 = 1,792,110: "1 271 000 сумов в месяц". Reviewed. -/
theorem anchor_O2_UzTax_art380ExemptJanAug26_doc : True := trivial
-- provenance: statute (UP-91 minimum wage 1,271,000 x 1.41, TC art. 380)
theorem anchor_O2_UzTax_art380ExemptJanAug26 : UzTax.art380ExemptJanAug26 = 1792110 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lex_8283680_mrot_ru.html (sha256 580b48ead99dab80, offset 30843), in force: in force from 1 Sep 2026: Presidential Decree UP-115 cl. 3(b) sets the minimum wage at 1,360,000 UZS per month; TC art. 380 1.41 multiple. 1.41 * 1,360,000 = 1,917,600: "1 360 000 сумов в месяц". Reviewed. -/
theorem anchor_O2_UzTax_art380ExemptSepDec26_doc : True := trivial
-- provenance: statute (UP-115 minimum wage 1,360,000 x 1.41, TC art. 380)
theorem anchor_O2_UzTax_art380ExemptSepDec26 : UzTax.art380ExemptSepDec26 = 1917600 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uz_taxcode_lex_4674902_ru_20261211.txt (sha256 bbc5cf87521510be, offset 1950805), in force: in force 2026: Tax Code LexUZ 4674902 consolidated text fetched 2026-12-11 (held in law/). Art. 461(1): turnover-tax threshold "бир миллиард сўмдан ошмаган" (1,000,000,000 UZS; same threshold for individual entrepreneurs in 461(1)(2)). Checks: base 1e9 -> 1 % = 10,000,000; base 1,234,567,891 -> 10,000,000 + 15 % of 234,567,891 = 35,185,183.65 -> 35,185,184 (half-up) = 45,185,184. Not modelled: art. 461(2) exclusions, 462(8) pro rata: "солиқ даврида жами даромади бир миллиард сўмдан ошмаган Ўзбекистон Республикаси юридик шахслари". Reviewed. -/
theorem anchor_O2_UzTax_seTurnoverLimit26_doc : True := trivial
-- provenance: statute (TC art. 461(1) 1 bn UZS threshold; 1 % art. 467, 15 % art. 337)
theorem anchor_O2_UzTax_seTurnoverLimit26 : UzTax.seTurnoverLimit26 = 1000000000 := rfl
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard UzTax.seTax26 1000000000 == 10000000 && UzTax.seTax26 1234567891 == 45185184

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lex_8283680_mrot_ru.html (sha256 580b48ead99dab80, offset 24297), in force: in force 2026: UP-91 (held lex_7553336: 360,000 youngest child, Jan-Jun) and UP-115 (held lex_8283680: 386,000 youngest, from 1 Jul 2026). Annual base 6*360,000 + 6*386,000 = 4,476,000; 2nd child 6*165,000+6*177,000 = 2,052,000; 3rd+ 6*110,000+6*118,000 = 1,368,000. Check: 3 children aged 2, 5, 7, wages 1,000,000 -> 7,896,000. Per-capita income limit 715,000 (mprMonthly26) not anchored (stat.uz source not held): "386 000 сумов — на одного младшего ребенка". Reviewed. -/
theorem anchor_O2_UzTax_childBenefit26_doc : True := trivial
-- provenance: statute (UP-91 / UP-115 child benefit amounts)
#guard UzTax.childBenefit26 { id := "t", year := 2026, adults := [{ wages := 1000000 }], children := [{ age := 2 }, { age := 5 }, { age := 7 }] } == 7896000

/- Child benefit age limit, PKM 35 annex 3 (lex.uz/docs/8027513, held law/lex_8027513_pkm35_uz_20261213.html):
«энг кичик ёки ягона боласи ўн саккиз ёшга тўлмаган оилага ... болалар нафақаси тайинланади». One adult, wages
1 000 000, family of 2: limit 12 × 2 × 715 000 = 17 160 000 > 1 000 000. Child aged 17 (youngest 3-17):
6 × 275 000 + 6 × 295 000 = 3 420 000. Child aged 18: no child under 18, benefit 0. -/
-- provenance: statute (PKM 35 annex 3, child under 18; UP-91/UP-115 amounts)
#guard UzTax.childBenefit26 { id := "t", year := 2026, adults := [{ wages := 1000000 }], children := [{ age := 17 }] } == 3420000
#guard UzTax.childBenefit26 { id := "t", year := 2026, adults := [{ wages := 1000000 }], children := [{ age := 18 }] } == 0
