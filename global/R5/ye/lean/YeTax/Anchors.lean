import YeTax.Basic

/-!
# YeTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itl17_en.txt (sha256 28a1a9b18cfccc41, offset 69129), in force: Income Tax Law No. 17 of 2010 art. 62 (English text saved in ye/law; no later amendment saved): 120 000 exempt, next 120 000 10 %, next 600 000 15 %, above 840 000 20 %: "120,000 Riyal The annual exemption limit  The next 120,000 Riyal 10%  The next 600,000 15%  Any amount in excess of YR 840,000 20%.". Reviewed. -/
theorem anchor_YeTax_sched : YeTax.sched = TaxKernel.Schedule.ofList [(0, 0), (120000, 10 * 100), (240000, 15 * 100), (840000, 20 * 100)] := by decide
