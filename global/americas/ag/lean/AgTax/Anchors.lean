import AgTax.Basic

/-!
# AgTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ss_coll_amend_2016_ocr_o3b.txt (sha256 98bc5ec73cadffa4, offset 4044), in force: S.I. 60 of 2016 Schedule 2 Part 1: wages up to a maximum of $6,500.00 per month (= 78,000 a year); in force 2026 (no later amendment found in ag/law, exchange/law/AG or the antigua-and-barbuda-law mirror; 2026 Budget Statement 4.12.2025 changes no rate): "$1,500.00 per week and $6,500.00 per month". Reviewed.b. -/
theorem anchor_AgTax_ceiling_o3b : AgTax.ceiling = 6500 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ss_coll_amend_2016_ocr_codeaudit.txt (sha256 f1bff41e2ab7e720, offset 3897), in force: S.I. 60 of 2016 Schedule 1 row 2025, private employee 7 %, total 16 % (reg. 4(1)(b)(ii) 'maximum of 16% by 1st January, 2025'); ceiling Schedule 2 $6,500 a month; in force 2026 (no later amendment found in ag/law, exchange/law/AG or the antigua-and-barbuda-law mirror; 2026 Budget Statement 4.12.2025 changes no rate): "2025 16% 0% 15% 7% 9% 16%". Reviewed.b. -/
theorem anchor_AgTax_ssPrivate_o3b : AgTax.ssPrivate.sched = TaxKernel.Schedule.flat (7 * 100) ∧ AgTax.ssPrivate.ceiling = 6500 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ss_coll_amend_2016_ocr_o3b.txt (sha256 98bc5ec73cadffa4, offset 2047), in force: S.I. 60 of 2016 reg. 4(1)(a)(ii): public service total 'maximum of 15% by 1st January, 2025'; Schedule 1 row 2025 public employer 9 % (law/ss_coll_amend_2016_ocr_codeaudit.txt '2025 16% 0% 15%': the public employee/employer cells are OCR-garbled, the employer 9 % is read from the S.I. 60 Schedule 1 as cited in the model); employee 15 - 9 = 6 %; in force 2026 (no later amendment found in ag/law, exchange/law/AG or the antigua-and-barbuda-law mirror; 2026 Budget Statement 4.12.2025 changes no rate): "shared equally between employer and employee to a maximum of 15% by 1*". Reviewed.b. -/
theorem anchor_AgTax_ssPublic_o3b : AgTax.ssPublic.sched = TaxKernel.Schedule.flat ((15 - 9) * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mb_regs_2011.txt (sha256 5d8acae71e3ed287, offset 13684), in force: Medical Benefits Regulations 2011 reg. 17(2): employed person 16 to 60, 3½ %; in force 2026 (no later amendment found in ag/law, exchange/law/AG or the antigua-and-barbuda-law mirror; 2026 Budget Statement 4.12.2025 changes no rate): "16 years or over but who has not attained 60 years of age shall be 3½% of that person’s salary or wages". Reviewed.b. -/
theorem anchor_AgTax_mbUnder60_o3b : AgTax.mbUnder60.sched = TaxKernel.Schedule.flat 350 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mb_regs_2011.txt (sha256 5d8acae71e3ed287, offset 13881), in force: Medical Benefits Regulations 2011 reg. 17(3): employed person 60 to 70, 2½ %; in force 2026 (no later amendment found in ag/law, exchange/law/AG or the antigua-and-barbuda-law mirror; 2026 Budget Statement 4.12.2025 changes no rate): "60 years or over but who has not attained 70 years of age shall be 2½% of that person’s salary or wages". Reviewed.b. -/
theorem anchor_AgTax_mb60to70_o3b : AgTax.mb60to70.sched = TaxKernel.Schedule.flat 250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mb_regs_2011.txt (sha256 5d8acae71e3ed287, offset 13684), in force: Medical Benefits Regulations 2011 reg. 17(2),(3): age bounds 16, 60, 70; 3½ % and 2½ % of 100,000 = 3,500 and 2,500; in force 2026 (no later amendment found in ag/law, exchange/law/AG or the antigua-and-barbuda-law mirror; 2026 Budget Statement 4.12.2025 changes no rate): "16 years or over but who has not attained 60 years of age shall be 3½% of that person’s salary or wages". Reviewed.b. -/
theorem anchor_AgTax_mb_o3b : AgTax.mb { age := 15, wages := 100000 } = 0 ∧ AgTax.mb { age := 16, wages := 100000 } = 35 * 100 ∧ AgTax.mb { age := 60, wages := 100000 } = 25 * 100 ∧ AgTax.mb { age := 70, wages := 100000 } = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ss_coll_amend_2016_ocr_o3b.txt (sha256 98bc5ec73cadffa4, offset 3931), in force: S.I. 60 of 2016 Schedule 2 Part 1 'Under the age of 16 NIL'; rates 7 % private, 6 % public (Schedule 1 row 2025); the pensionable-age NIL row is not modelled (reported in unsupported); in force 2026 (no later amendment found in ag/law, exchange/law/AG or the antigua-and-barbuda-law mirror; 2026 Budget Statement 4.12.2025 changes no rate): "Under the age of 16 NIL". Reviewed.b. -/
theorem anchor_AgTax_ss_o3b : AgTax.ss false { age := 15, wages := 50000 } = 0 ∧ AgTax.ss false { age := 16, wages := 50000 } = 7 * 50000 / 100 ∧ AgTax.ss true { age := 16, wages := 50000 } = 6 * 50000 / 100 := by decide
