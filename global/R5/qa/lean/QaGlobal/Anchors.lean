import QaGlobal.Consumption
import QaGlobal.Corporate
import QaGlobal.Social
import QaGlobal.Y2026.Consumption

/-!
# QaGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/qa_excise_2_2026_schedules.txt (sha256 e7f3361cb68dbd56, offset 426), in force: Law No. 2 of 2026 amending Excise Tax Law 25/2018, Schedule 2 (in force 2026-07-07): sweetened drinks below 5 g/100 ml zero, 5-7.99 g QAR 0.77 per litre, 8 g and above QAR 1.06 per litre: "مـحـتـوى الـسـكـر والمـحـلـيـات‬ ‫الـسـلـع االنـتـقـائـيـة‬ ‫مـنـخـفـض الـسـكـر‬ ‫المـشـروبات المـحـالة‬ ‫صـفـر الـضـريـبـة‬ ‫(أقـل مـن ‪ 5‬جـم‪ 100/‬مـل)‬ ‫مـتـوسـطـة الـسـكـر‬ ‫‪ 0.77‬ريـال قـطـري‪/‬لـتـر‬ ‫(مـن ‪ 7.99 – 5‬جـم‪ 100/‬مـل)‬ ‫مـرتـفـعـة الـسـكـر‬ ‫‪ 1.06‬ريـال قـطـري‪/‬لـتـر‬ ‫(أكـبـر أو يـسـاوي ‪ 8‬جـم". Reviewed.B. -/
theorem anchor_QaGlobal_Y2026_sweet_o7b : (QaGlobal.Y2026.sweet "x").sugarBands = [(5 * 1000, 77, 100), (8 * 1000, 106, 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/qa_excise_25_2018_table_text.txt (sha256 193ac2bf57e8ecfc, offset 227), in force: Excise Tax Law No. 25 of 2018, attached table (files.almeezan.gov.qa attachment 16834): tobacco 100 %, carbonated drinks 50 %, energy drinks 100 %; in force 2026 until 2026-07-07 (Law 2/2026 Schedule 1 applies from that date, see Y2026): "جدول السلع الانتقائية السلعة نسبة الضريبة التبغ ومشتقاته 100% المشروبات الغازية 50% مشروبات الطاقة 100% السلع ذات الطبيعة الخاصة 100%". Reviewed.B. -/
theorem anchor_QaGlobal_excise_o7b : QaGlobal.excise.map (·.adValoremBp) = [100 * 100, 100 * 100, 50 * 100, 100 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/qa_social_1_2022_current.txt (sha256 aa41da22eb88f128, offset 8211), in force: Social Insurance Law No. 1 of 2022 (Qatar), consolidated Ministry of Justice record (api.moj.gov.qa, read 2026-11-28), in force 2025 and 2026; art. 11: employer 14 % on the contribution salary up to QAR 100,000 a month (x 12 months); art. 3 (1) age 18 in QaGlobal.minAge: "مادة 11 يُحسب الاشتراك للمؤمّن عليه على أساس راتب حساب الاشتراك بما لا يزيد على (100,000) مائة ألف ريال، وتُسدد الاشتراكات بنسبة (21%) واحد وعشرين في المائة، وذلك على النحو التالي: 1- (7%) سبعة في المائة، تُستقطع من راتب حساب الاشتراك من المؤمّن عليه. 2- (14%) أربعة عشر في المائة، تُسددها جهة العمل عن راتب حساب الاشتراك.". Reviewed.B. -/
theorem anchor_QaGlobal_legacySocial_o7b : QaGlobal.employerRateBp = 14 * 100 ∧ QaGlobal.monthlyCap = 100000 ∧ QaGlobal.months = 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/qa_social_1_2022_current.txt (sha256 aa41da22eb88f128, offset 8769), in force: Social Insurance Law No. 1 of 2022 (Qatar), consolidated Ministry of Justice record (api.moj.gov.qa, read 2026-11-28), in force 2025 and 2026; art. 12 (1): housing allowance counted up to QAR 6,000 a month: "مادة 12 يُحسب اشتراك المؤمّن عليه من القطاعين الحكومي والخاص عن إضافة بدل السكن لراتب حساب الاشتراك، وفق القواعد التالية: 1- ألا يتجاوز بدل السكن مبلغ (6,000) ستة آلاف ريال شهرياً.". Reviewed.B. -/
theorem anchor_QaGlobal_contributionSalaryProfile_o7b : QaGlobal.housingCap = 6000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/qa_social_1_2022_current.txt (sha256 aa41da22eb88f128, offset 4848), in force: Social Insurance Law No. 1 of 2022 (Qatar), consolidated Ministry of Justice record (api.moj.gov.qa, read 2026-11-28), in force 2025 and 2026; art. 3 (1): insured person at least 18 years: "مادة 3 يُشترط لسريان أحكام هذا القانون على الموظفين والعاملين القطريين لدى جهة عمل من القطاعين الحكومي أو الخاص، توافر الشرطين التاليين: 1 - ألا يقل عمر المؤمّن عليه عن (18) ثماني عشرة سنة.". Reviewed.B. -/
theorem anchor_QaGlobal_social_o7b : QaGlobal.minAge = 18 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/law-2018-24_income_tax.txt (sha256 664690129bedd318, offset 22163), in force: Income Tax Law No. 24 of 2018 (Qatar), law/law-2018-24_income_tax.txt (in law/ but never compared): art. 9 (2): final withholding of 5 % of the gross amount on royalties, interest, commissions and services (dividends: art. 4 (8) exemption, not anchored): "2- مع مراعاة أحكام الاتفاقيات الضريبية، تخضع لاستقطاع نهائي من المنبع بنسبة (5%) خمسة بالمائة من المبلغ الإجمالي لها، الإتاوات والفوائد والعمولات ومقابل الخدمات". Reviewed. -/
theorem anchor_QaGlobal_wht_a21 : (QaGlobal.wht.rules.filter (fun r => r.kind != .dividend)).map (·.rateBp) = [5 * 100, 5 * 100, 5 * 100] := by decide
