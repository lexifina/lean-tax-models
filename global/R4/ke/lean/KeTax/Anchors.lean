import KeTax.Basic

/-!
# KeTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 344769), in force: Income Tax Act (Cap. 470), KRA official consolidation 2026 (as amended by Finance Act No. 19 of 2026), Third Schedule Head B para 1; used unchanged by the 2026 model (KeGlobal.Y2026.Pit) (amount and rate cells join in the number scanner: no text_values): "Rate in each shilling On the ﬁrst Ksh. 288,000 10% On the next Ksh. 100,000 25% On the next Ksh. 5,612,000 30% On the next Ksh. 3,600,000 32.5% On all income over 9,600,000 35%". Reviewed. -/
theorem anchor_KeTax_sched : KeTax.sched = TaxKernel.Schedule.ofList [(0, 1000), (288000, 2500), (288000 + 100000, 3000), (288000 + 100000 + 5612000, 3250), (9600000, 3500)] ∧ 288000 + 100000 + 5612000 + 3600000 = 9600000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ke_income_tax_act_2026_kra_official.pdf.txt (sha256 28a7dc8309187e91, offset 343603), in force: Income Tax Act (Cap. 470), KRA consolidation 2026, Third Schedule Head A para 1 (amount in words: no text_values): "The amount of the personal relief shall be twenty-eight thousand eight hundred shillings". Reviewed. -/
theorem anchor_KeTax_personalRelief : KeTax.personalRelief = 28800 := by decide
