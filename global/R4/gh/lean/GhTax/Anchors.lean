import GhTax.Basic

/-!
# GhTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_income_tax_amendment_no2_act_2023_act1111.ocr.txt (sha256 e000b5abf07eecb2, offset 944), in force: Income Tax (Amendment) (No. 2) Act, 2023 (Act 1111), First Schedule para 1 (1) of Act 896 as substituted, in force to 31.8.2026 (Act 1178 from 1.9.2026), OCR of the saved PDF: nil / 5 / 10 / 17.5 / 25 / 30 % on 5,880 / 1,320 / 1,560 / 38,000 / 192,000 / 366,240, 35 % exceeding 600,000 (explicit reading: row 7 threshold): "1. | First GH¢5,880 Nil 2. | Next GH¢1,320 5 per cent 3. | Next GH¢1,560 10 per cent 4. | Next GH¢38,000 17.5 per cent 5. | Next GH¢192,000 25 per cent 6. | Next GH¢366,240 30 per cent 7. | Exceeding GH¢600,000 35 per cent". Reviewed. -/
theorem anchor_GhTax_schedExplicit : GhTax.schedExplicit = TaxKernel.Schedule.ofList [(0, 0), (5880, 5 * 100), (5880 + 1320, 10 * 100), (5880 + 1320 + 1560, 175 * 10), (5880 + 1320 + 1560 + 38000, 25 * 100), (5880 + 1320 + 1560 + 38000 + 192000, 30 * 100), (600000, 35 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gh_income_tax_amendment_no2_act_2023_act1111.ocr.txt (sha256 e000b5abf07eecb2, offset 944), in force: Income Tax (Amendment) (No. 2) Act, 2023 (Act 1111), as schedExplicit; chain reading: 35 % after the six printed bands (5,880 + 1,320 + 1,560 + 38,000 + 192,000 + 366,240 = 605,000): "1. | First GH¢5,880 Nil 2. | Next GH¢1,320 5 per cent 3. | Next GH¢1,560 10 per cent 4. | Next GH¢38,000 17.5 per cent 5. | Next GH¢192,000 25 per cent 6. | Next GH¢366,240 30 per cent 7. | Exceeding GH¢600,000 35 per cent". Reviewed. -/
theorem anchor_GhTax_schedChain : GhTax.schedChain = TaxKernel.Schedule.ofList [(0, 0), (5880, 5 * 100), (5880 + 1320, 10 * 100), (5880 + 1320 + 1560, 175 * 10), (5880 + 1320 + 1560 + 38000, 25 * 100), (5880 + 1320 + 1560 + 38000 + 192000, 30 * 100), (5880 + 1320 + 1560 + 38000 + 192000 + 366240, 35 * 100)] := by decide
