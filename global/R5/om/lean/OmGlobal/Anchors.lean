import OmGlobal.Y2026.Model

/-!
# OmGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/om_rd2017009.txt (sha256 c9d3b96bf927ed5e, offset 8836), in force: Royal Decree 9/2017 amending the Income Tax Law (RD 28/2009), art. 112 as replaced: 15 % of the taxable income of an establishment; point 100 000: "المادة (١١٢) “يكون حساب الضريبة المنصوص عليها في هذا الباب بتطبيق معدل (١٥٪) خمسة عشر بالمائة من الدخل الخاضع للضريبة لأي مؤسسة أو شركة عمانية أو منشأة مستقرة عن أي سنة ضريبية". Reviewed. -/
theorem anchor_OmGlobal_Y2026_establishmentTax : OmGlobal.Y2026.establishmentTax 100000 = 15 * 100000 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mjla_rd52_2023.txt (sha256 3a133700a9569d31, offset 28647), in force: Social Protection Law (RD 52/2023, in force 1.1.2024) art. 37: childhood benefit OMR 10 a month per child (x 12 a year): "املــادة ( ‪) 37‬‬ ‫ت�ستحق منفعة الطفولة بواقع (‪ )10‬ع�شرة رياالت عمانية �شهريا لكل طفل". Reviewed. -/
theorem anchor_OmGlobal_Y2026_childhoodBenefitAnnualPerChild26 : OmGlobal.Y2026.childhoodBenefitAnnualPerChild26 = 10 * 12 := by decide
