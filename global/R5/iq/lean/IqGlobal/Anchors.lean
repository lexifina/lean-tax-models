import IqGlobal.Consumption
import IqGlobal.Corporate
import IqGlobal.Property

/-!
# IqGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itl113.html.txt (sha256 7e73f420c7705ee8, offset 21120), in force: Income Tax Law 113/1982 as amended, GCT consolidation (tax.mof.gov.iq, saved law/itl113.html.txt); in force 2025 and unchanged for the 2026 key, art. 13(1)(ج)-(هـ) (15 % flat) and art. 11(1) (loss set-off at most half of taxable income): "ج- دخل الشركات المحدودة المسؤولية بنسبة ثابتة مقدارها 15%. د- دخل الشركات المساهمة الخاصة بنسبة ثابتة مقدارها 15%.". Reviewed. -/
-- provenance: statute (ITL 113/1982 art. 13: 'دخل الشركات المحدودة المسؤولية بنسبة ثابتة مقدارها 15%' -> 1500 bp; art. 11(1): 'لا يسمح بتنزيل اكثر من نصف الدخل الخاضع للضريبة' -> half = 5000 bp)
theorem anchor_IqGlobal_it_o5 : IqGlobal.it.sched = TaxKernel.Schedule.flat 1500 ∧ IqGlobal.it.lossExcessBp = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itl113.html.txt (sha256 7e73f420c7705ee8, offset 25281), in force: Income Tax Law 113/1982 as amended, GCT consolidation (tax.mof.gov.iq, saved law/itl113.html.txt); in force 2025 and unchanged for the 2026 key, art. 19(1): "أ – فوائد السندات والرهنيات والقروض والودائع والسلفات ب- التخصيصات السنوية أو الرواتب التقاعدية أو الدفعات السنوية الأخرى وتكون نسبة الضريبة الواجبة التأدية عن مثل هذه المبالغ (15%) في المائة". Reviewed. -/
-- provenance: statute (ITL 113/1982 art. 19(1)(أ): 'فوائد السندات والرهنيات والقروض والودائع ... (15%) في المائة' -> interest 1500 bp)
theorem anchor_IqGlobal_iqWht_o5 : (IqGlobal.iqWht.rules.head?).map (·.rateBp) = some 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iq_rett162.txt (sha256 aba05d15c028b9a6, offset 4568), in force: Real Estate Tax Law 162/1959 as amended (saved law/iq_rett162.txt), art. 2(2); in force 2025 and unchanged for the 2026 key: "تنزل نسبة (10%) عشر من المئة من الإيراد السنوي لكل عقار عن مصاريف صيانة واندثار العقار قبل احتساب ضريبة العقار". Reviewed. -/
-- provenance: statute (Real Estate Tax Law 162/1959 art. 2(2): 'تنزل نسبة (10%) ... من الإيراد السنوي لكل عقار عن مصاريف صيانة واندثار العقار'; net 90 %: 1 234 567 x 0.9 = 1 111 110.3, floor 1 111 110)
theorem anchor_IqGlobal_netRevenue_o5 : IqGlobal.netRevenue 1234567 = 1111110 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/iq_rcc36_1997_gct.txt (sha256 9a939e2e0261db23, offset 2949), in force: RCC (dissolved) Decision No. 36 of 1997 item First, GCT text (tax.mof.gov.iq, archived 2023-09-25), in force 1/6/1997 and unamended for 2025-2026: 10 % sales tax on hotel and restaurant services. Conditions: rate modelled; establishment class modelled by input flags.: "بنسة (10%) عشر". Reviewed. -/
theorem anchor_IqGlobal_salesTax : IqGlobal.salesTax.standard = 10 * 100 := by decide
