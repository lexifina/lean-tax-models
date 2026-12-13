import MyTax.Basic

/-!
# MyTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_reprint_20231101_wb.txt (sha256 cafadc446c8a973a, offset 644181), in force: Income Tax Act 1967 (Act 53), Laws of Malaysia reprint as at 1 November 2023 (AGC, an archived copy; .txt derived); no later amendment of the provision held; Schedule 1 Part I para 1: 0 / 1 / 3 / 6 / 11 / 19 / 25 / 26 / 28 / 30 per cent on bands of 5,000 / 15,000 / 15,000 / 15,000 / 20,000 / 30,000 / 300,000 / 200,000 / 1,400,000: "For every ringgit of the first 5,000 0 per cent For every ringgit of the next 15,000 1 per cent For every ringgit of the next 15,000 3 per cent For every ringgit of the next 15,000 6 per cent For every ringgit of the next 20,000 11 per cent For every ringgit of the next 30,000 19 per cent For every ringgit of the next 300,000 25 per cent For every ringgit of the next 200,000 26 per cent For every ". Reviewed. -/
theorem anchor_MyTax_sched : MyTax.sched = TaxKernel.Schedule.ofList [(0, 0), (5000, 1 * 100), (20000, 3 * 100), (35000, 6 * 100), (50000, 11 * 100), (70000, 19 * 100), (100000, 25 * 100), (400000, 26 * 100), (600000, 28 * 100), (2000000, 30 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_reprint_20231101_wb.txt (sha256 cafadc446c8a973a, offset 210460), in force: Income Tax Act 1967 (Act 53), Laws of Malaysia reprint as at 1 November 2023 (AGC, an archived copy; .txt derived); no later amendment of the provision held; s. 46 (1) (a): RM 9,000: "personal deductions of— (a) nine thousand ringgit for that individual in respect of himself and his dependent relatives (if any), or for that Hindu joint family;". Reviewed. -/
theorem anchor_MyTax_individualRelief : MyTax.individualRelief = 9000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_reprint_20231101_wb.txt (sha256 cafadc446c8a973a, offset 48932), in force: Income Tax Act 1967 (Act 53), Laws of Malaysia reprint as at 1 November 2023 (AGC, an archived copy; .txt derived); no later amendment of the provision held; s. 6A (2) (a): RM 400 where chargeable income does not exceed RM 35,000: "A rebate shall be granted for a year of assessment in the following amounts: (a) four hundred ringgit in the case of an individual who has been allowed a deduction under paragraph 46(1)(a) for that year of assessment where his chargeable income for that year of assessment does not exceed thirty-five thousand ringgit;". Reviewed. -/
theorem anchor_MyTax_rebate : MyTax.rebate = 400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_reprint_20231101_wb.txt (sha256 cafadc446c8a973a, offset 48932), in force: Income Tax Act 1967 (Act 53), Laws of Malaysia reprint as at 1 November 2023 (AGC, an archived copy; .txt derived); no later amendment of the provision held; s. 6A (2) (a): RM 35,000 limit: "A rebate shall be granted for a year of assessment in the following amounts: (a) four hundred ringgit in the case of an individual who has been allowed a deduction under paragraph 46(1)(a) for that year of assessment where his chargeable income for that year of assessment does not exceed thirty-five thousand ringgit;". Reviewed. -/
theorem anchor_MyTax_rebateLimit : MyTax.rebateLimit = 35000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_ita1967_act53_online2026_agc_20261127.txt (sha256 fd880f1835ec5516, offset 248383), in force: Income Tax Act 1967 [Act 53], Online Version of Updated Text of Reprint as at 1 January 2026 (latest amendment Act 875; lom.agc.gov.my, copied by A24 from exchange/law/MY + ARCHIVE_INDEX): s. 47 (1) (a) four thousand ringgit for the wife: "Deduction for wife or former wife 47. (1) In the case of an individual resident for the basis year for a year of assessment who in that basis year had a wife living together with him, there shall, subject to subsections (3) and (4), be allowed for that year of assessment a deduction of— (a) four thousand ringgit for the wife; and (b) a further six thousand ringgit for the wife if she is a disabled". Reviewed. -/
theorem anchor_MyTax_spouseRelief_a24 : MyTax.spouseRelief = 4000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_epf1991_act452_online2026_agc.txt (sha256 eb753917c471464a, offset 142407), in force: Employees Provident Fund Act 1991 [Act 452] Third Schedule, AGC Online 2026 text as at 1 October 2025; in force 2026 Part A (first rows): "From 0.01 to 10.00 NIL NIL NIL From 10.01 to 20.00 3.00 3.00 6.00 From 20.01 to 40.00 6.00 5.00 11.00". Reviewed. -/
theorem anchor_O3_MyEpf : MyTax.epfMonthly 10 40 = 0 ∧ MyTax.epfMonthly 20 40 = 3 ∧ MyTax.epfMonthly 4910 40 = 542 ∧ MyTax.epfMonthly 5150 40 = 572 ∧ MyTax.epfMonthly 20000 40 = 2200 ∧ MyTax.epfMonthly 30000 40 = 3300 ∧ MyTax.epfMonthly 5000 60 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_epf1991_act452_online2026_agc.txt (sha256 eb753917c471464a, offset 156153), in force: Employees Provident Fund Act 1991 [Act 452] Third Schedule, AGC Online 2026 text as at 1 October 2025; in force 2026; annual = 12 x monthly row (61,800/12 = 5,150 -> 572 x 12 = 6,864): "From 5,100.01 to 5,200.00 624.00 572.00 1,196.00". Reviewed. -/
theorem anchor_O3_MyEpfAnnual : MyTax.epfAnnualExact 61800 45 = 6864 ∧ MyTax.epfAnnualExact 360000 45 = 39600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_socso1969_act4_online2026_agc.txt (sha256 9a6f34200ae130e2, offset 151374), in force: Employees' Social Security Act 1969 [Act 4] Third Schedule para. 2 Part I (as amended by Act A1724), AGC Online 2026 text as at 1 October 2024; in force 2026 items 1-3: "1. Wages up to RM30 … … … 40 sen 10 sen 50 sen 2. When wages exceed RM30 but not RM50 … 70 sen 20 sen 90 sen 3. When wages exceed RM50 but not RM70 … RM1.10 30 sen RM1.40". Reviewed. -/
theorem anchor_O3_MySocso : MyTax.socsoSen 30 40 = 10 ∧ MyTax.socsoSen 650 40 = 325 ∧ MyTax.socsoSen 150 40 = 85 ∧ MyTax.socsoSen 5050 40 = 2525 ∧ MyTax.socsoSen 5950 40 = 2975 ∧ MyTax.socsoSen 9000 40 = 2975 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/my_eis2017_act800_agc.txt (sha256 6c1e57afe01e960e, offset 89149), in force: Employment Insurance System Act 2017 [Act 800] Second Schedule para. 2 items 1-5 (AGC text), items 55-65 as substituted by Act A1725 s. 3 (in force 1 October 2024); in force 2026: "1. Wages up to RM30 … … … 5 sen 5 sen 10 sen 2. When wages exceed RM30 10 sen 10 sen 20 sen but not exceed RM50 3. When wages exceed RM50 15 sen 15 sen 30 sen but not exceed RM70 4. When wages exceed RM70 20 sen 20 sen 40 sen but not exceed RM100 5. When wages exceed RM100 25 sen 25 sen 50 sen but not exceed RM140". Reviewed. -/
theorem anchor_O3_MyEis : MyTax.eisSen 30 40 = 5 ∧ MyTax.eisSen 120 40 = 25 ∧ MyTax.eisSen 650 40 = 130 ∧ MyTax.eisSen 5950 40 = 1190 ∧ MyTax.eisSen 9000 40 = 1190 := by decide
