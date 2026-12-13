import LcTax.Basic

/-!
# LcTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lc_act_2_2026_ita_amendment_mirror.md (sha256 ecd2df18d846c5a9, offset 3237), in force: Income Tax (Amendment) Act No. 2 of 2026 (saint-lucia-law mirror @236c1140, ARCHIVE_INDEX line), text: 'From the 1st day of January, 2025'; in force 2026 (no later amendment of these sections in the mirror; Act 10 of 2026 adds s.59D and amends ss.96,134 only). s.44(4)(a). Conditions: Parts 6-7 aggregate excluding personal allowance and medical: modelled (child deductions + spouse + s.53 NIC in the cap); s.59D land interest exclusion: not modelled.: "must not exceed forty thousand dollars". Reviewed. -/
-- provenance: statute (ITA s.44(4)(a) as amended by Act 2 of 2026 'must not exceed forty thousand dollars')
theorem anchor_LcTax_parts67Cap_o6 : LcTax.parts67Cap = 40000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lc_act_2_2026_ita_amendment_mirror.md (sha256 ecd2df18d846c5a9, offset 4325), in force: Income Tax (Amendment) Act No. 2 of 2026 (saint-lucia-law mirror @236c1140, ARCHIVE_INDEX line), text: 'From the 1st day of January, 2025'; in force 2026 (no later amendment of these sections in the mirror; Act 10 of 2026 adds s.59D and amends ss.96,134 only). s.48(1). Conditions: born in year / under 16 / student / invalid: input flags; maintained by the claimant: assumed for listed children (input).: "was a student or an invalid child, is entitled to a deduction of five thousand dollars". Reviewed. -/
-- provenance: statute (ITA s.48(1) as amended by Act 2 of 2026 'is entitled to a deduction of five thousand dollars')
theorem anchor_LcTax_s48Deduction_o6 : LcTax.s48Deduction = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lc_act_2_2026_ita_amendment_mirror.md (sha256 ecd2df18d846c5a9, offset 4593), in force: Income Tax (Amendment) Act No. 2 of 2026 (saint-lucia-law mirror @236c1140, ARCHIVE_INDEX line), text: 'From the 1st day of January, 2025'; in force 2026 (no later amendment of these sections in the mirror; Act 10 of 2026 adds s.59D and amends ss.96,134 only). s.48(2). Condition child income: input (childIncome).: "any child whose income from any source during the income year exceeds five thousand dollars". Reviewed. -/
-- provenance: statute (ITA s.48(2) as amended by Act 2 of 2026 'exceeds five thousand dollars')
theorem anchor_LcTax_s48ChildIncomeLimit_o6 : LcTax.s48ChildIncomeLimit = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lc_act_2_2026_ita_amendment_mirror.md (sha256 ecd2df18d846c5a9, offset 5056), in force: Income Tax (Amendment) Act No. 2 of 2026 (saint-lucia-law mirror @236c1140, ARCHIVE_INDEX line), text: 'From the 1st day of January, 2025'; in force 2026 (no later amendment of these sections in the mirror; Act 10 of 2026 adds s.59D and amends ss.96,134 only). s.49(2). Conditions: student child aged 10 or more: input flags.: "the deduction allowable under this section is five thousand dollars in respect of any one child". Reviewed. -/
-- provenance: statute (ITA s.49(2) as amended by Act 2 of 2026 'five thousand dollars in respect of any one child')
theorem anchor_LcTax_s49Deduction_o6 : LcTax.s49Deduction = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lc_act_2_2026_ita_amendment_mirror.md (sha256 ecd2df18d846c5a9, offset 5523), in force: Income Tax (Amendment) Act No. 2 of 2026 (saint-lucia-law mirror @236c1140, ARCHIVE_INDEX line), text: 'From the 1st day of January, 2025'; in force 2026 (no later amendment of these sections in the mirror; Act 10 of 2026 adds s.59D and amends ss.96,134 only). s.50(2). Conditions: university student: input flag.: "the deduction allowable under this section is ten thousand dollars in respect of any one person". Reviewed. -/
-- provenance: statute (ITA s.50(2) as amended by Act 2 of 2026 'ten thousand dollars in respect of any one person')
theorem anchor_LcTax_s50Deduction_o6 : LcTax.s50Deduction = 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lc_ita_schedule5_agc.html (sha256 e2a6b29d4709c4ed, offset 22468), in force: ITA Cap. 15.02 Schedule 5, Attorney General's Chambers revised laws page (copy of exchange/law/LC, ARCHIVE_INDEX line), amended by Act 21 of 2022, rows for 2023 onward; no later amendment of Schedule 5 in the mirror (Acts 2 and 10 of 2026 do not touch it) -> in force 2026. Para 1: 15 % first 15,000; 'On the next $15,000 viz. 15,001 – 30,000' 20 %; 'On the remainder' 30 %.: "On the first $15,000 and under". Reviewed. -/
-- provenance: statute (ITA Sched. 5 para 1 (2023-): 'On the first $15,000 and under' 15%, 'On the next $15,000 viz. 15,001 – 30,000' 20%, 'On the remainder' 30%)
theorem anchor_LcTax_sched_o6 : LcTax.sched = TaxKernel.Schedule.ofList [(0, 1500), (15000, 2000), (30000, 3000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lc_ita_schedule6_agc.html (sha256 44c1028cd4d9203a, offset 21400), in force: ITA Cap. 15.02 Schedule 6 (s.45), AGC revised laws page (ARCHIVE_INDEX line); not amended by Acts 2 or 10 of 2026 (mirror) -> in force 2026. Condition resident individual: modelled.: "$ 25,000 effective 1 January, 2023". Reviewed. -/
-- provenance: statute (ITA Sched. 6 '2023 $ 25,000 effective 1 January, 2023')
theorem anchor_LcTax_personalAllowance_o6 : LcTax.personalAllowance = 25000 := by decide
