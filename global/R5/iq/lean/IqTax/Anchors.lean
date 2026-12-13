import IqTax.Basic

/-!
# IqTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itl113.html.txt (sha256 7e73f420c7705ee8, offset 20813), in force: Income Tax Law 113/1982 as amended, GCT consolidation (tax.mof.gov.iq, saved law/itl113.html.txt); in force 2025 and unchanged for the 2026 key, art. 12(5): "يمنح دافع الضريبة اعفاءا” اضافيا” من دفع الضريبة على مبلغ 300 الف دينار عراقي اذا كان قد تجاوز الثالثة والستين من العمر". Reviewed. -/
-- provenance: statute (ITL 113/1982 art. 12(5): 'اعفاءا” اضافيا” ... على مبلغ 300 الف دينار عراقي اذا كان قد تجاوز الثالثة والستين من العمر'; age 64 > 63 gives 300 000, age 63 does not exceed 63 so 0)
theorem anchor_IqTax_ageExtra_o5 : IqTax.ageExtra { age := 64 } = 300000 ∧ IqTax.ageExtra { age := 63 } = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itl113.html.txt (sha256 7e73f420c7705ee8, offset 19371), in force: Income Tax Law No. 113 of 1982 art. 13 (a) as amended (CPA Order 49 of 2004 rates; consolidation saved in iq/law): resident individuals 3 % to 250 000, 5 % to 500 000, 10 % to 1 000 000, 15 % above (thousand dinars): "3% على المبالغ التي يصـل قدرهــا الى (250) الف د.ع. – بنسبة 5% على المبالغ التي تتجاوز (250) الف د.ع وحتى (500) الف د.ع. – بنسبة 10% على المبالغ التي تتجاوز (500) الف د.ع وحتى مليون د.ع. – بنسبة 15% على المبالغ التي تتجاوز مليون د.ع.". Reviewed. -/
theorem anchor_IqTax_sched : IqTax.sched = TaxKernel.Schedule.ofList [(0, 3 * 100), (250000, 5 * 100), (500000, 10 * 100), (1000000, 15 * 100)] := by decide
