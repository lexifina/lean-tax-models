import JoGlobal.Y2026.Pit
import JoGlobal.Y2026.Social

/-!
# JoGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jo_ssc_ceiling2026.html (sha256 3525d7808153852f, offset 301), in force: Social Security Corporation (ssc.gov.jo) statement: the maximum insurable wage for 2026 is JOD 3,733 a month (SSL art. 2 / 90 indexation): "الضمان: (3733) ديناراً الحد الأعلى للأجر المشمول بأحكام القانون الذي تُحتسب الاشتراكات على أساسه و(623) ديناراً سقف بدل التعطل لعام 2026". Reviewed. -/
theorem anchor_JoGlobal_Y2026_joCap26 : JoGlobal.Y2026.joCap26 = 12 * 3733 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jo_ssl_en_2025.txt (sha256 3fcd7f83caf54dd6, offset 60550), in force: Social Security Law No. 1 of 2014 as amended (English consolidation 2025, law/jo_ssl_en_2025): art. 48 (b) employee 1 % unemployment, art. 59 (a) (2) employee 6.5 % old-age = 7.5 %; ceiling JOD 3,733 a month for 2026 (SSC statement, law/jo_ssc_ceiling2026.html): "Article (48) The Unemployment Insurance shall be financed from the following sources: a. Monthly contributions paid by the firm at the rate of (0.5%) of the insured’s wages. b. Monthly contributions deducted by the firm at the rate of (1%) of the insured’s wages. c. Interest and fines imposed due to noncompliance with the provisions of this Insurance. d. Any contribution paid by the State Treasury". Reviewed. -/
theorem anchor_JoGlobal_Y2026_Pit_ssc2026 : JoGlobal.Y2026.Pit.ssc2026.sched = TaxKernel.Schedule.flat (650 + 100) ∧ JoGlobal.Y2026.Pit.ssc2026.ceiling = 12 * 3733 := by decide
