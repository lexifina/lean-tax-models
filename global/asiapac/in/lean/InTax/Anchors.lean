import InTax.Basic

/-!
# InTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt (sha256 276f7978f27e6a79, offset 108208), in force: Income-tax Act, 2025 (Act 30 of 2025, e-gazette 265620 of 21.8.2025), in force from 1.4.2026 (s. 1(3): "it shall come into force on the 1st April, 2026"); applies to tax year 2026-27: s. 19(1) Table Sl. 2(a) standard deduction 75 000 under the s. 202(1) regime: "(a) ₹ 75000 or the salary, whichever is less, where income-tax is computed under section 202(1);". Reviewed. -/
theorem anchor_InTax_sdNew_o3 : InTax.sdNew = 75000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt (sha256 276f7978f27e6a79, offset 108305), in force: Income-tax Act, 2025 (Act 30 of 2025, e-gazette 265620 of 21.8.2025), in force from 1.4.2026 (s. 1(3): "it shall come into force on the 1st April, 2026"); applies to tax year 2026-27: s. 19(1) Table Sl. 2(b) standard deduction 50 000 in any other case: "(b) ₹ 50000 or the salary, whichever is less, in any other case.". Reviewed. -/
theorem anchor_InTax_sdOld_o3 : InTax.sdOld = 50000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt (sha256 276f7978f27e6a79, offset 445328), in force: Income-tax Act, 2025 (Act 30 of 2025, e-gazette 265620 of 21.8.2025), in force from 1.4.2026 (s. 1(3): "it shall come into force on the 1st April, 2026"); applies to tax year 2026-27: s. 123 (successor of 1961 Act s. 80C/80CCE), aggregate of the Schedule XV sums allowed up to 150 000: "as does not exceed ₹ 150000". Reviewed. -/
theorem anchor_InTax_cap80C_o3 : InTax.cap80C = 150000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/in_egazette_271439_finance_act_2026_2026-03-30.txt (sha256 93ff0ed2a206f71e, offset 56308), in force: Finance Act, 2026 (e-gazette 271439 of 30.3.2026) s. 3 and First Schedule, for the tax year commencing 1.4.2026 under Act 30 of 2025: s. 3 Health and Education Cess 4 % of income-tax and surcharge (model unit: basis points): "to be called the “Health and Education Cess on income-tax”, calculated at the rate of 4% of such income-tax and surcharge". Reviewed. -/
theorem anchor_InTax_cessRate_o3 : InTax.cessRate = 4 * 100 := by decide
