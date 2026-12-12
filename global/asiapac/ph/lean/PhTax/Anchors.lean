import PhTax.Basic

/-!
# PhTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/train/p03.txt (sha256 9fb7614f5a1ebfd6, offset 570), in force: Republic Act No. 10963 (TRAIN, signed 19.12.2017), official copy (law/SOURCES.tsv: ra10963.pdf) with the OCR text by reviewer R3 in law/train, s. 5 amending NIRC s. 24 (A) (2) (a): the schedule effective January 1, 2023 and onwards (the OCR prints the header year as 2028): 0 % to 250,000, 15 % / 22,500 + 20 % / 102,500 + 25 % / 402,500 + 30 % / 2,202,500 + 35 % above 8,000,000; points at each band top: "“Not over P250,000 ...... coven OH “Over P250,000 but not over P400,000 .......... 15% of the excess over P250,000 "Over P400,000 but not over P800,000 .......... P22,500 + 20% of the excess over P400,000 “Over P800,000 but not over P2,000,000 ......._ P102,500 + 25% of the excess over P800,000 “Over P2,000,000 but not over P8,000,000....._ P402,500 + 30% of the . excess over P2,000,000 “Over P8,0". Reviewed. -/
theorem anchor_PhTax_sched : PhTax.sched = TaxKernel.Schedule.ofList [(0, 0), (250000, 15 * 100), (400000, 20 * 100), (800000, 25 * 100), (2000000, 30 * 100), (8000000, 35 * 100)] ∧ PhTax.sched.tax TaxKernel.Rule.unitDown 400000 = 22500 ∧ PhTax.sched.tax TaxKernel.Rule.unitDown 800000 = 102500 ∧ PhTax.sched.tax TaxKernel.Rule.unitDown 2000000 = 402500 ∧ PhTax.sched.tax TaxKernel.Rule.unitDown 8000000 = 2202500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/train/p06.txt (sha256 255ba23ed44a2e15, offset 2487), in force: Republic Act No. 10963 (TRAIN, signed 19.12.2017), official copy (law/SOURCES.tsv: ra10963.pdf) with the OCR text by reviewer R3 in law/train, amending NIRC s. 32 (B) (7) (e): 13th month pay and other benefits excluded up to P90,000: "the total exclusion under this subparagraph shall not exceed Ninety thousand pesos (P90,000) which shall". Reviewed. -/
theorem anchor_PhTax_benefitsCap : PhTax.benefitsCap = 90000 := by decide
