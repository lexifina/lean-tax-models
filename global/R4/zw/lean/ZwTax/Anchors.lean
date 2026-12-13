import ZwTax.Basic

/-!
# ZwTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zw_acts_2024_007-finance-act_sec-005_gl_a1db0e8e.md (sha256 a1db0e8e93dcf8d1, offset 541), in force: Finance (No. 2) Act 7/2024 s. 5 (Schedule Part II) with s. 4 (s. 14(2)(a) bands) w.e.f. year of assessment from 1 January 2025; Finance Act 7/2025 ss. 5-6 do not change the bands or rates; lexifina/zimbabwe-law @8830e381; ZiG bands 33 600 / 100 800 / 336 000 / 672 000 / 1 008 000 at 0/20/25/30/35/40 % (x100 bp); in force 2026: "Up to ZiG33 600 . . . . . . . . . . . . ZiG33 601 to ZiG100 800 . . . . . . . . ZiG100 801 to ZiG336 000 . . . . . . . . ZiG336 001 to ZiG672 000 . . . . . . . . ZiG672 001 to ZiG1 008 000 . . . . . . . ZiG1 008 001 and more . . . . . . . . . Specified percentage % 0 20 25 30 35 40". Reviewed. -/
theorem anchor_ZwTax_sched_o8 : ZwTax.sched = TaxKernel.Schedule.ofList [(0, 0), (33600, 2000), (100800, 2500), (336000, 3000), (672000, 3500), (1008000, 4000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zw_acts_2023_013-finance_sec-003_gl_6a82fe9a.md (sha256 6a82fe9a9381fbdf, offset 909), in force: Finance Act 13/2023 s. 3 (b), Schedule Part II items 14(2)(b),(c),(e),(g),(i),(j) = 25 % (item list closes with ". . 25"), w.e.f. 1 January 2024, not amended by Acts 7/2024 or 7/2025; @8830e381; 25 % = 2500 bp; in force 2026: ""14(2)(b) Taxable income of individuals from trade or investment 14(2)(c) Taxable income of a company or trust". Reviewed. -/
theorem anchor_ZwTax_tradeRate_o8 : ZwTax.tradeRate = 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zw_chapters_23-04-finance_sec-014_gl_8141d7c6.md (sha256 8141d7c602948e57, offset 11377), in force: Finance Act [Chapter 23:04] s. 14 (7), year of assessment 1 January 2010 "and any subsequent year"; @8830e381; 3 % = 300 bp; in force 2026: "an AIDS levy equal to three per centum of the amount of income tax with which he or she is chargeable in terms of subsection (2)(a) or (b)". Reviewed. -/
theorem anchor_ZwTax_aidsLevy_o8 : ZwTax.aidsLevy = 300 := by decide
