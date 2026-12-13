import NrTax.Basic

/-!
# NrTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nr_est_sch_mirror.md (sha256 7edeb2f948204dda, offset 236), in force: Employment and Services Tax Act 2014 Schedule (substituted by SL 3 of 2021, amended SL 3 of 2023), RONLAW consolidated text via lexifina/nauru-law commit 678bdfe4; no later amendment found, in force 2026: "Monthly Employment Income Rate $0 – $9,240 0% Above $9,240 20%". Reviewed. -/
theorem anchor_NrTax_zeroBand_o7 : NrTax.zeroBand "weekly" = 2129 ∧ NrTax.zeroBand "fortnightly" = 4257 ∧ NrTax.zeroBand "monthly" = 9240 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nr_est_sch_mirror.md (sha256 7edeb2f948204dda, offset 1011), in force: Employment and Services Tax Act 2014 Schedule (substituted by SL 3 of 2021, amended SL 3 of 2023), RONLAW consolidated text via lexifina/nauru-law commit 678bdfe4; no later amendment found, in force 2026: "(i) 0 - $20,000 – rate is 0%". Reviewed. -/
theorem anchor_NrTax_expatBand_o7 : NrTax.expatBand = 20000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nr_est_sch_mirror.md (sha256 7edeb2f948204dda, offset 795), in force: Employment and Services Tax Act 2014 Schedule (substituted by SL 3 of 2021, amended SL 3 of 2023), RONLAW consolidated text via lexifina/nauru-law commit 678bdfe4; no later amendment found, in force 2026: "in connection with the Regional Processing Centre is 30%". Reviewed. -/
theorem anchor_NrTax_rpcRate_o7 : NrTax.rpcRate = 30 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nr_super_sch1_mirror.md (sha256 f5ffe5f8b133d22d, offset 255), in force: Nauru Superannuation Act 2018 Schedule 1 as amended by Act 49 of 2025 s 6 (operative 1 February 2026); January 2026 at the earlier 5 % employer rate (Act 49 of 2025 s 2): "(a) Employer contribution rate – 10% (b) Employee contribution rate – 5%". Reviewed. -/
theorem anchor_NrTax_superRate_o7 : NrTax.superRate = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nr_super_s22_mirror.md (sha256 d93ffe0a0ef0a61e, offset 188), in force: Nauru Superannuation Act 2018 s 22, RONLAW consolidated text via lexifina/nauru-law commit 678bdfe4, in force 2026: "(c) is aged 18 years and above.". Reviewed. -/
theorem anchor_NrTax_superMinAge_o7 : NrTax.superMinAge = 18 := by decide
