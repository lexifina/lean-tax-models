import PgGlobal.Y2026.Corporate
import PgGlobal.Y2026.Model

/-!
# PgGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pg_ita2025_pdis_20261211_ocr.txt (sha256 b1dc5925acdeed2b, offset 311768), in force: Income Tax Act 2025 (No. 11 of 2025), certified print (pdis.parliament.gov.pg, scanned; text by OCR, law/pg_ita2025_pdis_20261211_ocr.txt), effective 1 January 2026: Schedule 1 Part II (8)-(10) PGK 450 / 300 / 1,050 with s. 56 (2) (a)-(b) 15 % / 10 % and (4) (a) 35 % (same OCR text, s. 56); points: tax 10 000 with 1 and 3 dependants, tax 2 000 with 1 and 5 (cap 1 050 binds), tax 0: "(8) The amount specified for the purposes of Section 56(2)(a)(ii) is PGK 450.00. ° (9) The amount specified for the purposes of Section 56(2)(b)(ii) is PGK300.00. . (10) The amount specified for the purposes of Section 56(4)(a)(ii) is PGK1,050.00.". Reviewed. -/
theorem anchor_PgGlobal_Y2026_dependantCreditFor : PgGlobal.Y2026.dependantCreditFor 10000 1 = 450 ∧ PgGlobal.Y2026.dependantCreditFor 10000 3 = 450 + 2 * 300 ∧ PgGlobal.Y2026.dependantCreditFor 2000 1 = 15 * 2000 / 100 ∧ PgGlobal.Y2026.dependantCreditFor 2000 5 = 1050 ∧ PgGlobal.Y2026.dependantCreditFor 0 2 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pg_ita2025_pdis_20261211_ocr.txt (sha256 b1dc5925acdeed2b, offset 305410), in force: Income Tax Act 2025 (No. 11 of 2025), certified print (pdis.parliament.gov.pg, scanned; text by OCR, law/pg_ita2025_pdis_20261211_ocr.txt), effective 1 January 2026: Schedule 1 Part I (5) (d) any other company 30 % (the rate follows the dotted leader in the OCR text: 'aaaeesees30%'): "(5) The rate of income tax applicable to a company - » (a) for an approved superannuation fund.......0..0.ccccccccccsssseceeeeeeeeesesesndS% (6) for anon-approved superannuation fund. ............cccccecesssceeeeeeeeeseess3O% (c) for a financial institution licensed to operate as a commercial bank under the Banks and Financial Institutions Act 2000 are - (i) 35% of the taxable income under K300 In". Reviewed. -/
theorem anchor_PgGlobal_Y2026_Corporate_cit26 : PgGlobal.Y2026.Corporate.cit26.sched = TaxKernel.Schedule.flat (30 * 100) := by decide
