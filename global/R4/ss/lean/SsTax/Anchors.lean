import SsTax.Basic

/-!
# SsTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2425_ocr1-45_20261213.txt (sha256 4fea82c4bf69c7c2, offset 8463), in force: Financial Act 2024/25 (NRA, in force 1 Jul 2024); latest enacted Act: the FY2025/26 and FY2026/27 Finance Bills (MoFP) are unsigned drafts, so it continues for 2026 (Taxation Act 2009 rates stand until amended): "(a) Taxable incomes less than SSP 20,000 per month are not subject to tax zero per cent (0%). (b) Taxable incomes ranging from 20,001 but does not exceedSSP40,000 per month are charged at the rate of five percent (5%). (c) Taxable income from SSP 40,001 but does not exceed SSP 57,000 per month are charged at the rate of ten percent (10%). (d) Taxable incomes from SSP 57,001 but does not exceed SSP". Reviewed.B. -/
-- provenance: statute (Financial Act 2024/25 s. 4(2)(a)-(e): monthly bands 20,000/40,000/57,000/90,000 SSP at 0/5/10/15/20 % = bp)
theorem anchor_O2B_SsTax_sched : SsTax.sched = TaxKernel.Schedule.ofList [(0, 0), (20000, 500), (40000, 1000), (57000, 1500), (90000, 2000)] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2425_ocr1-45_20261213.txt (sha256 4fea82c4bf69c7c2, offset 8463), in force: Financial Act 2024/25 (NRA, in force 1 Jul 2024); latest enacted Act: the FY2025/26 and FY2026/27 Finance Bills (MoFP) are unsigned drafts, so it continues for 2026 (Taxation Act 2009 rates stand until amended): "(a) Taxable incomes less than SSP 20,000 per month are not subject to tax zero per cent (0%). (b) Taxable incomes ranging from 20,001 but does not exceedSSP40,000 per month are charged at the rate of five percent (5%). (c) Taxable income from SSP 40,001 but does not exceed SSP 57,000 per month are charged at the rate of ten percent (10%). (d) Taxable incomes from SSP 57,001 but does not exceed SSP". Reviewed.B. -/
-- provenance: statute (Financial Act 2024/25 s. 4(2)(b)-(e): 20,001-40,000 at 5 %, 40,001-57,000 at 10 %, 57,001-90,000 at 15 %, 90,001+ at 20 %)
theorem anchor_O2B_SsTax_slabRate : SsTax.slabRate 20000 = 0 ∧ SsTax.slabRate 20001 = 500 ∧ SsTax.slabRate 40001 = 1000 ∧ SsTax.slabRate 57001 = 1500 ∧ SsTax.slabRate 90001 = 2000 := by decide
