import BaTax.Params

/-!
# BaTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fmf_102395_zakon_o_porezu_na_dohodak.txt (sha256 9cdfdf86c34eaf04, offset 30861), in force: Zakon o porezu na dohodak FBiH, FMF consolidation (SN FBiH 10/08, 9/10, 44/11, 7/13, 65/13; no later amendment held) čl. 24 (1): 3.600,00 KM: "umanjuje se za osnovni lični odbitak u visini od 3.600,00 KM". Reviewed. -/
theorem anchor_BaTax_basicDeduction : BaTax.basicDeduction = 3600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fmf_102395_zakon_o_porezu_na_dohodak.txt (sha256 9cdfdf86c34eaf04, offset 31274), in force: Zakon o porezu na dohodak FBiH, FMF consolidation (SN FBiH 10/08, 9/10, 44/11, 7/13, 65/13; no later amendment held) čl. 24 (2) 1): 0,5 (thousandths): "1) 0,5 osnovnog ličnog odbitka iz stava (1) ovog člana za izdržavanog bračnog druga". Reviewed. -/
theorem anchor_BaTax_spouseFactor : BaTax.spouseFactor = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fmf_102395_zakon_o_porezu_na_dohodak.txt (sha256 9cdfdf86c34eaf04, offset 31418), in force: Zakon o porezu na dohodak FBiH, FMF consolidation (SN FBiH 10/08, 9/10, 44/11, 7/13, 65/13; no later amendment held) čl. 24 (2) 2)-4): 0,5 / 0,7 / 0,9 (thousandths): "2) 0,5 osnovnog ličnog odbitka iz stava (1) ovog člana za izdržavano prvo dijete, 3) 0,7 osnovnog ličnog odbitka iz stava (1) ovog člana za izdržavano drugo dijete, 4) 0,9 osnovnog ličnog odbitka iz stava (1) ovog člana za izdržavano treće i svako sljedeće dijete". Reviewed. -/
theorem anchor_BaTax_childFactors : BaTax.childFactors = [5 * 100, 7 * 100, 9 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fmf_102395_zakon_o_porezu_na_dohodak.txt (sha256 9cdfdf86c34eaf04, offset 27233), in force: Zakon o porezu na dohodak FBiH, FMF consolidation (SN FBiH 10/08, 9/10, 44/11, 7/13, 65/13; no later amendment held) čl. 21 (8) 1): 30 %: "(8) Troškovi koji se priznaju u procentu od prihoda ostvarenog na osnovu iznajmljivanja imovine iznose: 1) 30% prihoda ostvarenog od iznajmljivanja nepokretne imovine". Reviewed. -/
theorem anchor_BaTax_rentCostRate : BaTax.rentCostRate = 30 * 100 := by decide
