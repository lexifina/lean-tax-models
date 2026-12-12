import DmGlobal.Y2026.Req31CbcPenalty
import DmGlobal.Y2026.Social

/-!
# DmGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dss_ee_er_rate_table_2012-2031_2024-12.txt (sha256 1d9b2d7cd2451093, offset 1117), in force: Dominica Social Security, Appendix A Table of contribution rates (December 2024 edition): from January 2026 employer 8.00 % (employee 6.75 %); the insurable-earnings ceiling 7,000 a month is not in this table and is not anchored: "From January 2026 6.75% 8.00% 14.75%". Reviewed. -/
theorem anchor_DmGlobal_Y2026_Social_ss26 : DmGlobal.Y2026.Social.ss26.sched = TaxKernel.Schedule.flat (8 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/income_tax_cbc_reporting_act_4_2025.txt (sha256 cf63036269330f1d, offset 20624), in force: Income Tax (Country-by-Country Reporting) Act, Act 4 of 2025, s. 17 (2): EC$5,000 for each day: "the enterprise is liable to a further pecuniary penalty of five thousand dollars for each day or part thereof for". Reviewed. -/
theorem anchor_DmGlobal_Y2026_Req31CbcPenalty_dailyPenaltyXcd : DmGlobal.Y2026.Req31CbcPenalty.dailyPenaltyXcd = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/income_tax_cbc_reporting_act_4_2025.txt (sha256 cf63036269330f1d, offset 3922), in force: Income Tax (Country-by-Country Reporting) Act, Act 4 of 2025, s. 2 (1): less than USD 850 million: "“Excluded MNE Group” means, with respect to any fiscal year of a Group, a Group which has a total consolidated group revenue of less than eight hundred and fifty million United". Reviewed. -/
theorem anchor_DmGlobal_Y2026_Req31CbcPenalty_mneThresholdUsd : DmGlobal.Y2026.Req31CbcPenalty.mneThresholdUsd = 850000000 := by decide
