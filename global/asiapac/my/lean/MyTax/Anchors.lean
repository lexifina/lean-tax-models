import MyTax.Basic

/-!
# MyTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_reprint_20231101_wb.txt (sha256 cafadc446c8a973a, offset 644181), in force: Income Tax Act 1967 (Act 53), Laws of Malaysia reprint as at 1 November 2023 (AGC, an archived copy; .txt derived); no later amendment of the provision held; Schedule 1 Part I para 1: 0 / 1 / 3 / 6 / 11 / 19 / 25 / 26 / 28 / 30 per cent on bands of 5,000 / 15,000 / 15,000 / 15,000 / 20,000 / 30,000 / 300,000 / 200,000 / 1,400,000: "For every ringgit of the first 5,000 0 per cent For every ringgit of the next 15,000 1 per cent For every ringgit of the next 15,000 3 per cent For every ringgit of the next 15,000 6 per cent For every ringgit of the next 20,000 11 per cent For every ringgit of the next 30,000 19 per cent For every ringgit of the next 300,000 25 per cent For every ringgit of the next 200,000 26 per cent For every ". Reviewed. -/
theorem anchor_MyTax_sched : MyTax.sched = TaxKernel.Schedule.ofList [(0, 0), (5000, 1 * 100), (20000, 3 * 100), (35000, 6 * 100), (50000, 11 * 100), (70000, 19 * 100), (100000, 25 * 100), (400000, 26 * 100), (600000, 28 * 100), (2000000, 30 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_reprint_20231101_wb.txt (sha256 cafadc446c8a973a, offset 210460), in force: Income Tax Act 1967 (Act 53), Laws of Malaysia reprint as at 1 November 2023 (AGC, an archived copy; .txt derived); no later amendment of the provision held; s. 46 (1) (a): RM 9,000: "personal deductions of— (a) nine thousand ringgit for that individual in respect of himself and his dependent relatives (if any), or for that Hindu joint family;". Reviewed. -/
theorem anchor_MyTax_individualRelief : MyTax.individualRelief = 9000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_reprint_20231101_wb.txt (sha256 cafadc446c8a973a, offset 48932), in force: Income Tax Act 1967 (Act 53), Laws of Malaysia reprint as at 1 November 2023 (AGC, an archived copy; .txt derived); no later amendment of the provision held; s. 6A (2) (a): RM 400 where chargeable income does not exceed RM 35,000: "A rebate shall be granted for a year of assessment in the following amounts: (a) four hundred ringgit in the case of an individual who has been allowed a deduction under paragraph 46(1)(a) for that year of assessment where his chargeable income for that year of assessment does not exceed thirty-five thousand ringgit;". Reviewed. -/
theorem anchor_MyTax_rebate : MyTax.rebate = 400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_reprint_20231101_wb.txt (sha256 cafadc446c8a973a, offset 48932), in force: Income Tax Act 1967 (Act 53), Laws of Malaysia reprint as at 1 November 2023 (AGC, an archived copy; .txt derived); no later amendment of the provision held; s. 6A (2) (a): RM 35,000 limit: "A rebate shall be granted for a year of assessment in the following amounts: (a) four hundred ringgit in the case of an individual who has been allowed a deduction under paragraph 46(1)(a) for that year of assessment where his chargeable income for that year of assessment does not exceed thirty-five thousand ringgit;". Reviewed. -/
theorem anchor_MyTax_rebateLimit : MyTax.rebateLimit = 35000 := by decide
