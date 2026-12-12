import BbGlobal.Y2026.Social

/-!
# BbGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nis_earnings_ceiling_2026_20261211.txt (sha256 92dfa020c41cdbc7, offset 3902), in force: National Insurance and Social Security Service (nis.gov.bb) notice: maximum insurable earnings $5,360 a month from 1 January 2026, contribution rates unchanged; the anchor proves the ceiling only (the 12.75 % employer rate is not printed in the saved texts): "Effective January 1, 2026 The National Insurance and Social Security Service wishes to advise employers, employees, and self-employed persons of upcoming increases to the Insurable Earnings Ceiling. Effective January 1, 2026, the maximum insurable earnings ceiling will be as follows: $5,360 for monthly paid workers". Reviewed. -/
theorem anchor_BbGlobal_Y2026_Social_nis26 : BbGlobal.Y2026.Social.nis26.ceiling = 5360 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nis_rrf_2025_20261211.txt (sha256 d428a783c8e667c2, offset 4063), in force: NISSS notice Implementation of Resilience and Regeneration Fund (25.4.2025): employer 0.25 % from 1 April 2025, no ceiling: "For employers, a new contribution rate of 0.25% has been introduced.". Reviewed. -/
theorem anchor_BbGlobal_Y2026_Social_rrf26 : BbGlobal.Y2026.Social.rrf26.sched = TaxKernel.Schedule.flat 25 := by decide
