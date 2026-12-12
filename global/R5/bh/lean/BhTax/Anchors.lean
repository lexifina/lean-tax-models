import BhTax.Basic

/-!
# BhTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lloc_full_L2476.txt (sha256 76e85894d5f3d7eb, offset 15463), in force: Social Insurance Law (Decree-Law 24/1976) art. 17 first paragraph, LLOC consolidated Arabic text: maximum monthly insurable wage BHD 4,000 (the model holds the annual ceiling, 12 x 4,000): "ويكون الحد الأقصى للأجر الشهري الخاضع للاشتراك (4000 دينار) أربعة آلاف دينار". Reviewed. -/
theorem anchor_BhTax_ceiling : BhTax.ceiling = 4000 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lloc_K1422.txt (sha256 aae6c98ea6bc5ecc, offset 2244), in force: Law 14/2022 art. 1 replacing DL 24/1976 art. 33 (2): insured share 7 % (art. 4: 6 % on entry into force, 7 % from the start of the following year), LLOC text: "2- الحصة التي يلتزم بها المؤمن عليه وتقع على عاتقه بواقع (7%) من أجره شهرياً.". Reviewed. -/
theorem anchor_BhTax_oldAgeRate : BhTax.oldAgeRate = 7 * 100 := by decide
