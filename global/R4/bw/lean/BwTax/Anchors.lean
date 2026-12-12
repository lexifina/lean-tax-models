import BwTax.Basic

/-!
# BwTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bw_ita2026_burs_20261211.txt (sha256 cc8cd252c566a0b1, offset 234549), in force: Income Tax Act, 2026 (No. 13 of 2026, assent 29.06.26, commencement 01.07.2026; Supplement A to the Government Extraordinary Gazette of 1.7.2026, BURS download), Schedule 1 Part I para 1 resident individuals: 0 % to 48,000, 5 %, 1,800 + 12.5 %, 6,300 + 18.75 %, 13,050 + 25 %, 74,050 + 27.5 % (points at each band top): "Resident Individuals Taxable Income Rate 0 – 48,000 0 per cent 48, 001 – 84,000 0 + 5 per cent of excess 48, 000 84,001 – 120,000 1, 800 + 12.5 per cent of excess over P84, 000 120,001 – 156,000 6, 300 + 18.75 per cent of excess over P120, 000 156,001 – 400,000 13, 050 + 25 per cent of excess over P156, 000 400,001 and above 74, 050 + 27.5 per cent of excess over P400, 000". Reviewed. -/
theorem anchor_BwTax_sched : BwTax.sched = TaxKernel.Schedule.ofList [(0, 0), (48000, 5 * 100), (84000, 1250), (120000, 1875), (156000, 25 * 100), (400000, 2750)] ∧ BwTax.sched.tax TaxKernel.Rule.unitDown 84000 = 1800 ∧ BwTax.sched.tax TaxKernel.Rule.unitDown 120000 = 6300 ∧ BwTax.sched.tax TaxKernel.Rule.unitDown 156000 = 13050 ∧ BwTax.sched.tax TaxKernel.Rule.unitDown 400000 = 74050 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bw_ita2026_burs_20261211.txt (sha256 cc8cd252c566a0b1, offset 235275), in force: Income Tax Act, 2026 (No. 13 of 2026, assent 29.06.26, commencement 01.07.2026; Supplement A to the Government Extraordinary Gazette of 1.7.2026, BURS download), Schedule 1 Part I para 2 net aggregate gains of individuals: 0 % to 36,000, 5 %, 2,400 + 12.5 %, 6,900 + 18.75 %, 13,650 + 25 %, 74,650 + 27.5 %: "2. The rates of income tax on the net aggregate gain of individuals are — Net Aggregate Gain Rate 0 – 36,000 0 per cent 36,001 – 84,000 0+ 5 per cent of excess over P36 000 84,001 – 120,000 2, 400 + 12.5 per cent of excess over P84 000 120,001 – 156,000 6, 900 + 18.75 per cent of excess over P120 000 156, 001 – 400,000 13, 650 + 25 per cent of excess over P156 000 400,001 and above 74, 650 + 27.5 ". Reviewed. -/
theorem anchor_BwTax_gainSched : BwTax.gainSched = TaxKernel.Schedule.ofList [(0, 0), (36000, 5 * 100), (84000, 1250), (120000, 1875), (156000, 25 * 100), (400000, 2750)] ∧ BwTax.gainSched.tax TaxKernel.Rule.unitDown 84000 = 2400 ∧ BwTax.gainSched.tax TaxKernel.Rule.unitDown 120000 = 6900 ∧ BwTax.gainSched.tax TaxKernel.Rule.unitDown 156000 = 13650 ∧ BwTax.gainSched.tax TaxKernel.Rule.unitDown 400000 = 74650 := by decide
