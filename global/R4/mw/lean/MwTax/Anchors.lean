import MwTax.Basic

/-!
# MwTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw_taxation_amendment_act36_2025.txt (sha256 cd359324970349b7, offset 6984), in force: Taxation (Amendment) (No. 2) Act 2025 (Act No. 36 of 2025, published 30.12.2025) s. 6 (c), new Appendix B to the Eleventh Schedule of the Taxation Act Cap. 41:01; in force from 30.12.2025, so throughout 2026; 2026-27 Budget Policy Statement paras 118-142 (law/mw_budget_policy_statement_2026_27.txt) read: no change to this provision announced: "B—TABLE OF RATES OF INCOME TAX ON EMPLOYMENT INCOME Annual Taxable Income Rate First K2,040,000 .. .. .. 0% Next K16,800,000 . . .. .. 30% Next K101,160,000 . . .. .. 35% Excess of K120,000,000 .. .. 40%”.". Reviewed.b. -/
theorem anchor_MwTax_empSched_o3b : MwTax.empSched = TaxKernel.Schedule.ofList [(0, 0), (2040000, 30 * 100), (2040000 + 16800000, 35 * 100), (2040000 + 16800000 + 101160000, 40 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw_taxation_amendment_act36_2025.txt (sha256 cd359324970349b7, offset 6918), in force: Act No. 36 of 2025 s. 6 (c), new Appendix A (income other than employment income), in force from 30.12.2025, so throughout 2026; 2026-27 Budget Policy Statement paras 118-142 (law/mw_budget_policy_statement_2026_27.txt) read: no change to this provision announced: "First K2,040,000 .. .. .. .. 0% Excess of K2,040,000 .. .. .. 30%". Reviewed.b. -/
theorem anchor_MwTax_persSched_o3b : MwTax.persSched = TaxKernel.Schedule.ofList [(0, 0), (2040000, 30 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw_pension_act2011_sec12_mirror.md (sha256 f9dc8eeb40ac4bc8, offset 297), in force: Pension Act 2011 (Cap. 55:02) s. 12 (1) (b), lexifina malawi-law mirror of MalawiLII 2014-12-31 consolidation; the model cites the Pension Act No. 6 of 2023 s. 12 (1) (b) with the same 5 % words (2023 text not held: MalawiLII 403, mirror has no 2023 pension act); no change announced for 2026 in the 2026-27 Budget Policy Statement: "(a) a minimum of ten per cent by the employer; and (b) a minimum of five per cent by the employee". Reviewed.b. -/
theorem anchor_MwTax_pensionEmployee_o3b : MwTax.pensionEmployee.sched = TaxKernel.Schedule.flat (5 * 100) := by decide
