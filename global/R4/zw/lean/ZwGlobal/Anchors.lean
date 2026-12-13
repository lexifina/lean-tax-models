import ZwGlobal.Corporate
import ZwGlobal.Y2026.Consumption
import ZwGlobal.Y2026.Model

/-!
# ZwGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zw_zimra_pn_4441.pdf.txt (sha256 ec4be0be6e980e2f, offset 171), in force: ZIMRA Public Notice 4441 (VAT rate change, effective 1.1.2026): standard 15.5 %: "the change of VAT rate from 15% to 15.5% effective 01 January 2026". Reviewed. -/
theorem anchor_ZwGlobal_Y2026_vatX26 : ZwGlobal.Y2026.vatX26.standard = 155 * 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zw_acts_2023_013-finance_sec-003_gl_6a82fe9a.md (sha256 6a82fe9a9381fbdf, offset 974), in force: Finance Act 13/2023 s. 3 (b), Schedule Part II item 14(2)(c) company or trust 25 % (common rate printed after the item list: ". . 25"), w.e.f. 1 January 2024; unchanged by Acts 7/2024 and 7/2025; flat 2500 bp; in force 2026: "14(2)(c) Taxable income of a company or trust . . . . . . 14(2)(e)". Reviewed. -/
theorem anchor_ZwGlobal_citR_o8 : ZwGlobal.citR.sched = TaxKernel.Schedule.flat 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zw_chapters_23-04-finance_sec-015_gl_281ba5b0.md (sha256 281ba5b0a5d59909, offset 382), in force: Finance Act [Chapter 23:04] s. 15 (b) dividends 15 %; s. 19 fees "fifteen per centum" (law/zw_chapters_23-04-finance_sec-019_gl_32eec25f.md); s. 21 royalties "fifteen per centum" (law/zw_chapters_23-04-finance_sec-021_gl_b6250737.md); @8830e381; 1500 bp each; interest rule (0, repeal of s. 29) not covered by this anchor; in force 2026: "(b) in the case of any other dividend, at the rate of fifteen per centum;". Reviewed. -/
theorem anchor_ZwGlobal_whtR_o8 : (ZwGlobal.whtR.rules.map (·.rateBp)).take 3 = [1500, 1500, 1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zw_chapters_23-04-finance_sec-014_gl_8141d7c6.md (sha256 8141d7c602948e57, offset 11901), in force: Finance Act [Chapter 23:04] s. 14 (8), from 1 January 2010 and any subsequent year; @8830e381; 3 % = 300 bp; in force 2026: "in the case of a company or trust, an AIDS levy equal to three per centum of the amount of income tax with which the company or trust is chargeable in terms of subsection (2)(c)". Reviewed. -/
theorem anchor_ZwGlobal_aidsLevyBp_o8 : ZwGlobal.aidsLevyBp = 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zw_chapters_23-04-finance_sec-038_gl_e53ef2ee.md (sha256 e53ef2eefcb6c737, offset 118), in force: Finance Act [Chapter 23:04] s. 38 (consolidation @8830e381); Finance Act 7/2025 leaves s. 38 unchanged; 20 cents per dollar = 20 per 100; used by capitalGainsTax26; in force 2026: "shall be calculated at the rate of twenty United States cents for each United States dollar of the capital gain". Reviewed. -/
theorem anchor_ZwGlobal_Y2026_cgtRatePct_o8 : ZwGlobal.Y2026.cgtRatePct = 20 := by decide
