import AdTax.Params

/-!
# AdTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_lleis_2014-005_article-043.md (sha256 9323c2577267de71, offset 108), in force: Llei 5/2014 consolidated text (lexifina/andorra-law mirror @a4fbdda), in force 2026; no later amendment of this provision in the mirror amendment list. Article 43 (model docstring says art. 41).: "El tipus de gravamen de l’impost és el 10 per cent.". Reviewed. -/
-- provenance: statute (Llei 5/2014 art. 43 'el 10 per cent' = 1000 bp)
theorem anchor_AdTax_rate_o6 : AdTax.rate = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_lleis_2014-042_article-003.md (sha256 6c021bf5f62a4b87, offset 280), in force: Llei 5/2014 consolidated text (lexifina/andorra-law mirror @a4fbdda), in force 2026; no later amendment of this provision in the mirror amendment list. Art. 35.1 as worded by Llei 42/2014 art. 3. Conditions: resident taxpayer: modelled; incapacity increase 30.000: modelled in personalMinimum.: "en concepte de reducció per mínim personal exempt, en un import de 24.000 euros". Reviewed. -/
-- provenance: statute (art. 35.1 'un import de 24.000 euros')
theorem anchor_AdTax_personalMin_o6 : AdTax.personalMin = 24000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_lleis_2014-042_article-003.md (sha256 6c021bf5f62a4b87, offset 520), in force: Llei 5/2014 consolidated text (lexifina/andorra-law mirror @a4fbdda), in force 2026; no later amendment of this provision in the mirror amendment list. Art. 35.1 (Llei 42/2014 art. 3). Conditions: spouse without income: input flag.: "s’incrementa a 40.000 euros quan el cònjuge". Reviewed. -/
-- provenance: statute (art. 35.1 's'incrementa a 40.000 euros quan el cònjuge')
theorem anchor_AdTax_couplePersonalMin_o6 : AdTax.couplePersonalMin = 40000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_l2025_005_a79.md (sha256 949fd8ec01d57181, offset 3068), in force: Art. 35.2 a) as replaced by Llei 5/2025 art. 79.3 (in force 2025-04-10), applies 2026.: "a) 1.000 euros per cada descendent que sigui menor de 25 anys". Reviewed. -/
-- provenance: statute (art. 35.2 a) 'menor de 25 anys')
theorem anchor_AdTax_childAge_o6 : AdTax.childAge = 25 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_lleis_2014-005_article-013.md (sha256 8b4ddf152d98cf4e, offset 326), in force: Llei 5/2014 consolidated text (lexifina/andorra-law mirror @a4fbdda), in force 2026; no later amendment of this provision in the mirror amendment list. Art. 13.2 b) (only 13.2 a) amended, by Llei 18/2019).: "b) En concepte d’altres despeses, un 3 per cent dels rendiments íntegres del treball". Reviewed. -/
-- provenance: statute (art. 13.2 b) 'un 3 per cent' = 300 bp)
theorem anchor_AdTax_otherExpRate_o6 : AdTax.otherExpRate = 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_lleis_2014-005_article-013.md (sha256 8b4ddf152d98cf4e, offset 583), in force: Llei 5/2014 consolidated text (lexifina/andorra-law mirror @a4fbdda), in force 2026; no later amendment of this provision in the mirror amendment list. Art. 13.2 b).: "fins a un màxim de 2.500 euros.". Reviewed. -/
-- provenance: statute (art. 13.2 b) 'fins a un màxim de 2.500 euros')
theorem anchor_AdTax_otherExpCap_o6 : AdTax.otherExpCap = 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_lleis_2014-042_article-005.md (sha256 8962bb69c6111c1d, offset 448), in force: Llei 5/2014 consolidated text (lexifina/andorra-law mirror @a4fbdda), in force 2026; no later amendment of this provision in the mirror amendment list. Art. 46 as worded by Llei 42/2014 art. 5.: "una bonificació del 50 per cent de la quantitat que resulti d’aplicar el tipus de gravamen". Reviewed. -/
-- provenance: statute (art. 46 'bonificació del 50 per cent' = 5000 bp)
theorem anchor_AdTax_bonusShare_o6 : AdTax.bonusShare = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_lleis_2014-042_article-005.md (sha256 8962bb69c6111c1d, offset 756), in force: Llei 5/2014 consolidated text (lexifina/andorra-law mirror @a4fbdda), in force 2026; no later amendment of this provision in the mirror amendment list. Art. 46 (Llei 42/2014 art. 5).: "Aquesta bonificació no pot excedir la quantitat de 800 euros.". Reviewed. -/
-- provenance: statute (art. 46 'no pot excedir la quantitat de 800 euros')
theorem anchor_AdTax_bonusCap_o6 : AdTax.bonusCap = 800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_lleis_2014-005_article-037.md (sha256 7159448b8a5020ca, offset 66), in force: Llei 5/2014 consolidated text (lexifina/andorra-law mirror @a4fbdda), in force 2026; no later amendment of this provision in the mirror amendment list. Article 37 (model docstring says art. 39).: "La base de tributació de l’estalvi es redueix en un import de 3.000 euros". Reviewed. -/
-- provenance: statute (Llei 5/2014 art. 37 'un import de 3.000 euros')
theorem anchor_AdTax_savingsMin_o6 : AdTax.savingsMin = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_lleis_2016-002_disposicio-final-sisena.md (sha256 5715db04a1884af3, offset 508), in force: Llei 17/2008 art. 100.1 as replaced by Llei 2/2016 DF 6a (in force 2016-03-31); no later replacement found, applies 2026.: "Part empresarial | 7% Part assalariada | 3%". Reviewed. -/
-- provenance: statute (art. 100.1 'Part assalariada | 3%' = 300 bp)
theorem anchor_AdTax_cassGeneral_o6 : AdTax.cassGeneral = 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_lleis_2014-018_article-029.md (sha256 5cb6e6284e53b70e, offset 367), in force: Llei 17/2008 art. 103.2 as worded by Llei 18/2014 art. 29; applies 2026.: "Part empresarial | 8,5% Part assalariada | 3,5%". Reviewed. -/
-- provenance: statute (art. 103.2 'Part assalariada | 3,5%' = 350 bp)
theorem anchor_AdTax_cassRetirement_o6 : AdTax.cassRetirement = 350 := by decide
