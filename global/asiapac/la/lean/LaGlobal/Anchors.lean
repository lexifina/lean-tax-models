import LaGlobal.Y2026.Pit.Basic

/-!
# LaGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/la_ita2025_gazette2597_20261211_ocr_p24-26.txt (sha256 271d59fbe5d0026d, offset 1599), in force: Law on Income Tax (amended by NA resolution 164/NA of 25.6.2025, in force 1.9.2025), art. 50 (amended) annual table, Lao Official Gazette id 2597 p. 25 (law/la_ita2025_gazette2597_20261211.pdf, SHA-256 25b7fe4d... as cited by the model); figures read by English OCR of the scan: band 30m-60m / 60m-180m / 180m-300m / 300m-780m and cumulative tax 1,500,000 / 13,500,000 / 31,500,000 / 127,500,000 (the per-band column OCR reads a leading 1 as 4); anchored at the band tops: "fiw 30,000,000 ma 60,000,000 | 30,000,000 4,500,000 | 1,500,000 Fu 60,000,000 m 180,000,000 | 120,000,000 42,000,000 | 13,500,000 cfu 180,000,000 em 300,000,000 | 120,000,000 48,000,000 | 31,500,000 cfu 300,000,000 ma 780,000,000 | 480,000,000 96,000,000 | 127,500,000". Reviewed. -/
theorem anchor_LaTax26_sched2025Annual : LaTax26.sched2025Annual.tax TaxKernel.Rule.unitDown 30000000 = 0 ∧ LaTax26.sched2025Annual.tax TaxKernel.Rule.unitDown 60000000 = 1500000 ∧ LaTax26.sched2025Annual.tax TaxKernel.Rule.unitDown 180000000 = 13500000 ∧ LaTax26.sched2025Annual.tax TaxKernel.Rule.unitDown 300000000 = 31500000 ∧ LaTax26.sched2025Annual.tax TaxKernel.Rule.unitDown 780000000 = 127500000 := by decide
