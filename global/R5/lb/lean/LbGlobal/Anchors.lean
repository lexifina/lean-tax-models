import LbGlobal.Y2026.Social

/-!
# LbGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/legiliban_d887_2025.html (sha256 dd88ba6ad4122e8e, offset 9856), in force: Decree 887 of 14.8.2025 (Legiliban text), amending the Social Security Law art. 68 (2) ceiling: LBP 120,000,000 a month (NSSF memo 805, from August 2025; no later change held for 2026): "(الفقرة 2) من قانون الضمان الاجتماعي ليصبح 120.000.000 ل.ل (مئة وعشرون مليون ليرة لبنانية". Reviewed. -/
theorem anchor_LbGlobal_Y2026_sickCap26 : LbGlobal.Y2026.sickCap26 = 12 * 120000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/legiliban_d5101_2001.html (sha256 ff4f81ec1bbefa46, offset 10164), in force: Decree 5101/2001 art. 2 (Legiliban text): sickness and maternity 9 %, of which 2 % on the insured; ceiling LBP 120 m a month (Decree 887/2025, anchored in sickCap26); points below and above the ceiling: "مادة 2: حدد معدل الاشتراك المتوجب عن المضمون المتزوج والمضمون العازب على السواء لفرع ضمان المرض والامومة (تقديمات العناية الطبية ونفقات الدفن) المنصوص عليه في المادة 68 الفقرة (2) من قانون الضمان الاجتماعي بنسبة 9% (تسعة بالمئة) من الكسب المنصوص عليه في المادة الاولى يوزع كما يلي: ­ 7% (سبعة بالمئة) على عاتق صاحب العمل. ­2% (اثنين بالمئة) على عاتق المضمون.". Reviewed. -/
theorem anchor_LbGlobal_Y2026_socialEmployee26 : (LbGlobal.Y2026.socialEmployee26.run [] { id := "t", household := { id := "t", adults := [{ wages := 12 * 100000000 }] } } []).map (·.due) = [2 * 12 * 100000000 / 100] ∧ (LbGlobal.Y2026.socialEmployee26.run [] { id := "t", household := { id := "t", adults := [{ wages := 12 * 200000000 }] } } []).map (·.due) = [2 * 12 * 120000000 / 100] := by decide
