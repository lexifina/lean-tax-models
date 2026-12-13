import SyTax.Basic

/-!
# SyTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sy_law24_2003_income_tax_gl_e78c17e8.md (sha256 bc21faf853613098, offset 48491), in force: Income Tax Law 24/2003 art. 68 ORIGINAL 2003 text (monthly wage bands 5/7/9/11/13/20 % at 8000/12000/16000/20000/30000 SYP; bands of the exempt-excess per art. 69 exempt 5000); lexifina/syria-law @e78c17e8 blob 8d8e29bd; historical schedule (superseded by later amendments, LD 30/2023 for 2026), kept in the model for the 2003 worked examples; not the 2026 value: "· 5 بالمائة عن جزء الدخل الصافي الشهري الواقع بين الحد الأدنى المعفى و 8000 ليرة سورية وعن كل دفعة مقطوعة. · 7 بالمائة عن جزء الدخل الصافي الشهري الواقع بين 8001و 12000 ليرة سورية. · 9 بالمائة عن جزء الدخل الصافي الشهري الواقع بين 12001و 16000 ليرة سورية. · 11 بالمائة عن جزء الدخل الصافي الشهري الواقع بين 16001و 20000 ليرة سورية. · 13 بالمائة عن جزء الدخل الصافي الشهري الذي يتجاوز 20001و 30000 لير". Reviewed. -/
theorem anchor_SyTax_sched2003_o8 : SyTax.sched2003 = TaxKernel.Schedule.ofList [(0, 500), (8000, 700), (12000, 900), (16000, 1100), (20000, 1300), (30000, 2000)] := by decide
