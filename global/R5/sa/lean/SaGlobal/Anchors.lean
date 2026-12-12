import SaGlobal.Y2026.Consumption

/-!
# SaGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zatca/Regulations-of-Excise-Tax_2026.txt (sha256 e0d6e972ea3753c6, offset 4600), in force: Excise Tax Implementing Regulations (ZATCA, 2026 edition; art. 3 as amended by ZATCA Board resolution 25-06-06 of 28.12.2025, from 1.1.2026, law/zatca/Regulations-of-Excise-Tax_2026.txt): art. 3 (3) sweetened drinks: bands 1-2 zero, band 3 0.79, band 4 1.09 SAR per litre (band thresholds not anchored): "المادة الثالثة‪ :‬معدالت الضريبة‬ ‫‪1.‬يطبق معدل ضريبة قدره ‪ %100‬على منتجات التبغ‪.‬‬ ‫‪2.‬يطبق معدل ضريبة قدره ‪ %100‬على مشروبات الطاقة‪.‬‬ ‫‪3.‬يطبق معدل ضريبة على المشروبات المحالة‪ ،‬وفق ًا للتالي‪:‬‬ ‫●الشريحة األولى‪ :‬صفر ريال سعودي لكل لتر‪.‬‬ ‫●الشريحة الثانية‪ :‬صفر ريال سعودي لكل لتر‪.‬‬ ‫((( تــم تعديــل المــادة بموجــب قــرار مجلــس إدارة هيئــة الــزكاة والضريبــة والجمــارك رقــ". Reviewed. -/
theorem anchor_SaGlobal_Y2026_sweet : ((SaGlobal.Y2026.sweet "softDrinks").sugarBands.map fun b => (b.2.1, b.2.2)) = [(79, 100), (109, 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zatca/Regulations-of-Excise-Tax_2026.txt (sha256 e0d6e972ea3753c6, offset 4600), in force: Excise Tax Implementing Regulations (ZATCA, 2026 edition; art. 3 as amended by ZATCA Board resolution 25-06-06 of 28.12.2025, from 1.1.2026, law/zatca/Regulations-of-Excise-Tax_2026.txt): art. 3 (1)-(2): tobacco products 100 %, energy drinks 100 %: "المادة الثالثة‪ :‬معدالت الضريبة‬ ‫‪1.‬يطبق معدل ضريبة قدره ‪ %100‬على منتجات التبغ‪.‬‬ ‫‪2.‬يطبق معدل ضريبة قدره ‪ %100‬على مشروبات الطاقة‪.‬‬ ‫‪3.‬يطبق معدل ضريبة على المشروبات المحالة‪ ،‬وفق ًا للتالي‪:‬‬ ‫●الشريحة األولى‪ :‬صفر ريال سعودي لكل لتر‪.‬‬ ‫●الشريحة الثانية‪ :‬صفر ريال سعودي لكل لتر‪.‬‬ ‫((( تــم تعديــل المــادة بموجــب قــرار مجلــس إدارة هيئــة الــزكاة والضريبــة والجمــارك رقــ". Reviewed. -/
theorem anchor_SaGlobal_Y2026_excise26 : ((SaGlobal.Y2026.excise26.drop 2).map (·.adValoremBp)) = [100 * 100, 100 * 100, 100 * 100] := by decide
