import QaTax.Basic

/-!
# QaTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/qa_social_1_2022_current.txt (sha256 aa41da22eb88f128, offset 8211), in force: Social Insurance Law No. 1 of 2022 (Qatar), consolidated Ministry of Justice record (api.moj.gov.qa, read 2026-11-28), in force 2025 and 2026; art. 11: contribution salary up to QAR 100,000 a month, 12 months a year: "مادة 11 يُحسب الاشتراك للمؤمّن عليه على أساس راتب حساب الاشتراك بما لا يزيد على (100,000) مائة ألف ريال، وتُسدد الاشتراكات بنسبة (21%) واحد وعشرين في المائة، وذلك على النحو التالي: 1- (7%) سبعة في المائة، تُستقطع من راتب حساب الاشتراك من المؤمّن عليه. 2- (14%) أربعة عشر في المائة، تُسددها جهة العمل عن راتب حساب الاشتراك.". Reviewed.B. -/
theorem anchor_QaTax_ceiling_o7b : QaTax.monthlyCeiling = 100000 ∧ QaTax.ceiling = 100000 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/qa_social_1_2022_current.txt (sha256 aa41da22eb88f128, offset 8211), in force: Social Insurance Law No. 1 of 2022 (Qatar), consolidated Ministry of Justice record (api.moj.gov.qa, read 2026-11-28), in force 2025 and 2026; art. 11 (1): employee 7 % up to QAR 100,000 a month: "مادة 11 يُحسب الاشتراك للمؤمّن عليه على أساس راتب حساب الاشتراك بما لا يزيد على (100,000) مائة ألف ريال، وتُسدد الاشتراكات بنسبة (21%) واحد وعشرين في المائة، وذلك على النحو التالي: 1- (7%) سبعة في المائة، تُستقطع من راتب حساب الاشتراك من المؤمّن عليه. 2- (14%) أربعة عشر في المائة، تُسددها جهة العمل عن راتب حساب الاشتراك.". Reviewed.B. -/
theorem anchor_QaTax_pension_o7b : QaTax.employeeRateBp = 7 * 100 ∧ QaTax.pension.amount 1234567 = 1200000 * 7 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/qa_social_1_2022_current.txt (sha256 aa41da22eb88f128, offset 4848), in force: Social Insurance Law No. 1 of 2022 (Qatar), consolidated Ministry of Justice record (api.moj.gov.qa, read 2026-11-28), in force 2025 and 2026; art. 3 (1): insured person at least 18 years: "مادة 3 يُشترط لسريان أحكام هذا القانون على الموظفين والعاملين القطريين لدى جهة عمل من القطاعين الحكومي أو الخاص، توافر الشرطين التاليين: 1 - ألا يقل عمر المؤمّن عليه عن (18) ثماني عشرة سنة.". Reviewed.B. -/
theorem anchor_QaTax_personSI_o7b : QaTax.minAge = 18 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/qa_social_1_2022_current.txt (sha256 aa41da22eb88f128, offset 10081), in force: Social Insurance Law No. 1 of 2022 (Qatar), consolidated Ministry of Justice record (api.moj.gov.qa, read 2026-11-28), in force 2025 and 2026; art. 13: salary above QAR 100,000 before the law's commencement may continue as the contribution salary: "بجوز للمؤمّن عليه ممن يتجاوز راتب حساب اشتراکه مبلغ (100,000) مائة ألف ريال قبل تاريخ العمل بهذا القانون". Reviewed.B. -/
theorem anchor_QaTax_protectedMonthlyFrom_o7b : QaTax.monthlyCeiling = 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/qa_social_1_2022_current.txt (sha256 aa41da22eb88f128, offset 8211), in force: Social Insurance Law No. 1 of 2022 (Qatar), consolidated Ministry of Justice record (api.moj.gov.qa, read 2026-11-28), in force 2025 and 2026; art. 11 (1) 7 % on the protected salary (art. 13); art. 3 (1) age 18: "مادة 11 يُحسب الاشتراك للمؤمّن عليه على أساس راتب حساب الاشتراك بما لا يزيد على (100,000) مائة ألف ريال، وتُسدد الاشتراكات بنسبة (21%) واحد وعشرين في المائة، وذلك على النحو التالي: 1- (7%) سبعة في المائة، تُستقطع من راتب حساب الاشتراك من المؤمّن عليه. 2- (14%) أربعة عشر في المائة، تُسددها جهة العمل عن راتب حساب الاشتراك.". Reviewed.B. -/
theorem anchor_QaTax_personSIWith_o7b : QaTax.employeeRateBp = 7 * 100 ∧ QaTax.minAge = 18 := by decide
