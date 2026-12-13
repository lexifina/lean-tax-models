import SoTax.Basic

/-!
# SoTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mof_income_tax_manual_2025-11.txt (sha256 4d47553b036a2a44, offset 18066), in force: MoF Income Tax Manual Nov 2025 s. X(4) restating Law No. 37 of 2025 First Schedule para. 1(1); in force 2026: "per annum USD >1,200 - 6,000: 6% ▪ per annum USD >6,000 - 18,000: 12% ▪ per annum >USD 18,000: 18%". Reviewed.B. -/
theorem anchor_SoTax_sched : SoTax.sched.tax TaxKernel.Rule.unitDown 6000 = (6000 - 1200) * 6 / 100 ∧ SoTax.sched.tax TaxKernel.Rule.unitDown 18000 = 288 + (18000 - 6000) * 12 / 100 ∧ SoTax.sched.tax TaxKernel.Rule.unitDown 28000 = 1728 + (28000 - 18000) * 18 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/law37_2025_schedules_ocr_go11.txt (sha256 6b20cb899e0fe11c, offset 8495), in force: Law No. 37 of 2025 First Schedule para. 1(1) table row 3 (printed fixed amount $288 at $6,001); row 4 $1,788 printed; in force 2026: "$6,001 USD | $288 USD". Reviewed.B. -/
theorem anchor_SoTax_printedTicks : SoTax.printedTicks 6001 = 288 * 10000 + 1200 ∧ SoTax.printedTicks 18001 = 1788 * 10000 + 1800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/law37_2025_schedules_ocr_go11.txt (sha256 6b20cb899e0fe11c, offset 8643), in force: Law No. 37 of 2025 First Schedule para. 1(1) table row 4 (printed $1,788 above $18,000); in force 2026: "$18,000 USD $1,788 USD". Reviewed.B. -/
theorem anchor_SoTax_printedRows : SoTax.printedRows.map (·.base) = [0, 0, 288, 1788] ∧ SoTax.printedRows.map (·.lo) = [0, 1200, 6000, 18000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/law37_2025_schedules_ocr_go11.txt (sha256 6b20cb899e0fe11c, offset 9903), in force: Law No. 37 of 2025 First Schedule para. 1(3)(b)(i); in force 2026: "ka badan $18,000 USD lagu canshuurayo: i. bogolkiiba shan iyo toban (15%)". Reviewed.B. -/
theorem anchor_SoTax_taxWithGain : SoTax.taxWithGain SoTax.taxBand 18000 10000 = 1728 + 10000 * 15 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/law37_2025_schedules_ocr_go11.txt (sha256 6b20cb899e0fe11c, offset 12527), in force: Law No. 37 of 2025 First Schedule art. 5(1)(t)(i); in force 2026: "(dividend), waxaa lagu canshuurayaa bogolkiiba shan (5%)". Reviewed.B. -/
theorem anchor_SoTax_dividendTax : SoTax.dividendTax 200000 = 200000 * 5 / 100 := by decide
