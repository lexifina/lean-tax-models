import AeGlobal.Y2026.Model

/-!
# AeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fdl47-2022_ct_en.txt (sha256 d7e15eff1f58b7d7, offset 13818), in force: Federal Decree-Law No. 47 of 2022 art. 3 (1) (English consolidated text with FDL 60/2023): 9 % above the Cabinet threshold; the theorem checks only the 9 % marginal rate above it (the AED 375 000 threshold of Cabinet Decision 116/2023 is not saved): "Article 3 – Corporate Tax Rate 1. Corporate Tax shall be imposed on the Taxable Income at the following rates: a. 0% (zero percent) on the portion of the Taxable Income not exceeding the amount specified in a decision issued by the Cabinet at the suggestion of the Minister. b. 9% (nine percent) on Taxable Income that exceeds the amount specified in a decision issued by the Cabinet at the suggestio". Reviewed. -/
theorem anchor_AeGlobal_Y2026_naturalPersonCt : AeGlobal.Y2026.naturalPersonCt 1375000 - AeGlobal.Y2026.naturalPersonCt 1275000 = 9 * 100000 / 100 := by decide
