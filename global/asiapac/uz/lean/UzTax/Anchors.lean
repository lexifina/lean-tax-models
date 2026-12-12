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
