import LrTax.Basic

/-!
# LrTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lr_revenue_code_as_amended_2020_20261127.txt (sha256 daeb9948a500265b, offset 151512), in force: Liberia Consolidated Revenue Code as amended (2020), copied by A26 from exchange/law/LR + ARCHIVE_INDEX; s. 200 is not among the sections amended by the Tax Amendment Act of December 2024 (lr_tax_amendment_act_dec2024_gl_20261212.md) or of December 2025 (lr_tax_amendment_act_dec2025_preamble_gl_20261212.md); limit: no other amending act after 2020 is in the exchange or Global law liberia-law: s. 200 (a) natural persons: nil to 70,000, 5 % to 200,000, 15 % to 800,000, 25 % above: "1 0 to 70,000 Nil 2 70,001 to 200,000 5% of the excess over 70,000 3 200,001 to 800,000 6,500 + 15% of the excess over 200,000 4 800,001 and above 96,500 + 25% of the excess over 800,000". Reviewed. -/
theorem anchor_LrTax_sched_a26 : LrTax.sched = TaxKernel.Schedule.ofList [(0, 0), (70000, 5 * 100), (200000, 15 * 100), (800000, 25 * 100)] := by decide
