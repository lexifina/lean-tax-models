import AoTax.Basic

/-!
# AoTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dp227_18_inss_ocr_20261213.txt (sha256 86f58c6bbfcd381a, offset 11368), in force: Decreto Presidencial 227/18 art. 12 (27 Sep 2018); no later rate decree found, in force 2026: "A taxa contributiva é fixada em 8% para a Entidade Empregadora e 3% para o trabalhador". Reviewed.B. -/
-- provenance: statute (DP 227/18 art. 12 n.º 1: worker 3 % = 300 bp; 3 % of 1 234 567 = 37 037.01 -> 37 037)
theorem anchor_O2B_AoTax_inssRate : AoTax.inssRate = 300 ∧ AoTax.inss 1234567 = 37037 := by decide
