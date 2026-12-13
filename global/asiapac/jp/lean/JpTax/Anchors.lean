import JpTax.Tax

/-!
# JpTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jp_shotokuzeiho_egov_asof2026-11-27_20261127.txt (sha256 06e194a851c9f0dc, offset 157645), in force: 所得税法 第89条第1項 (e-Gov API consolidation as of 2026-11-27 (laws.e-gov.go.jp, copied by A25 from exchange/law/JP + ARCHIVE_INDEX; text = string values of the JSON)): 5 / 10 / 20 / 23 / 33 / 40 / 45 % at 195万 / 330万 / 695万 / 900万 / 1800万 / 4000万円; hundredths of a yen at every band end and at 5000万円: "百九十五万円以下の金額 TableColumn none Sentence 1 百分の五 TableRow TableColumn none none Sentence 1 百九十五万円を超え三百三十万円以下の金額 TableColumn none none Sentence 1 百分の十 TableRow TableColumn none none Sentence 1 三百三十万円を超え六百九十五万円以下の金額 TableColumn none none Sentence 1 百分の二十 TableRow TableColumn none none Sentence 1 六百九十五万円を超え九百万円以下の金額 TableColumn none none Sentence 1 百分の二十三 TableRow TableColumn none none Sentence 1 九百万円を超え". Reviewed. -/
theorem anchor_JpTax_tax89c_a25 : JpTax.tax89c 1950000 = 5 * (1950000 - 0) ∧ JpTax.tax89c 3300000 = 5 * (1950000 - 0) + 10 * (3300000 - 1950000) ∧ JpTax.tax89c 6950000 = 5 * (1950000 - 0) + 10 * (3300000 - 1950000) + 20 * (6950000 - 3300000) ∧ JpTax.tax89c 9000000 = 5 * (1950000 - 0) + 10 * (3300000 - 1950000) + 20 * (6950000 - 3300000) + 23 * (9000000 - 6950000) ∧ JpTax.tax89c 18000000 = 5 * (1950000 - 0) + 10 * (3300000 - 1950000) + 20 * (6950000 - 3300000) + 23 * (9000000 - 6950000) + 33 * (18000000 - 9000000) ∧ JpTax.tax89c 40000000 = 5 * (1950000 - 0) + 10 * (3300000 - 1950000) + 20 * (6950000 - 3300000) + 23 * (9000000 - 6950000) + 33 * (18000000 - 9000000) + 40 * (40000000 - 18000000) ∧ JpTax.tax89c 50000000 = 5 * (1950000 - 0) + 10 * (3300000 - 1950000) + 20 * (6950000 - 3300000) + 23 * (9000000 - 6950000) + 33 * (18000000 - 9000000) + 40 * (40000000 - 18000000) + 45 * (50000000 - 40000000) := by decide
