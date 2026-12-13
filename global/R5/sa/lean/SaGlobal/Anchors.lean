import SaGlobal.Consumption
import SaGlobal.Social
import SaGlobal.Transfers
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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat_2025.txt (sha256 c77d3506dcb13a41, offset 14533), in force: Saudi VAT Law (Royal Decree M/113, 1438H) art. 2 as amended (15 %), Bureau of Experts text via an archived copy 7.5.2025, in force 2026: "تطبق الضريبة بنسبة أساسية قدرها (15%) من قيمة التوريد أو الاستيراد". Reviewed. -/
theorem anchor_SaGlobal_vat : SaGlobal.vat.standard = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rett_2025.txt (sha256 3ae6e9ea87d771e2, offset 10575), in force: Real Estate Transaction Tax Law art. 2 (5 %), Bureau of Experts text via an archived copy 13.5.2025: "المادة الثانية تفرض الضريبة بنسبة قدرها (5%) خمسة بالمائة على التصرف العقاري". Reviewed. -/
theorem anchor_SaGlobal_rett : SaGlobal.rett.sched = TaxKernel.Schedule.flat (5 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sa_gosi_si1445_2025.txt (sha256 96162d76a589f503, offset 25197), in force: Social Insurance Law 1445H art. 8 (2) (SAR 45,000 a month): "2- يكون الحد الأعلى للأجر أو الراتب الخاضع للاشتراك (45,000)". Reviewed. -/
theorem anchor_SaGlobal_gosiCap : SaGlobal.gosiCap = 12 * 45000 := by decide
