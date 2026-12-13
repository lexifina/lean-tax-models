import IeTax.Params

/-!
# IeTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/swca2005_rev_20261211.txt (sha256 bb63e395d4f64832, offset 179977), in force: Social Welfare Consolidation Act 2005 s. 13(2)(a)-(b), Law Reform Commission revised act as of 2026-12-11 (the €352 / €424 / €12 / €352.01 PRSI credit figures, unchanged in 2026; the rate shown is the revised text's current rate): "(2) ( a ) Where in any contribution week a payment of not more than F107 [ € 352 ] per week (or the equivalent thereof in respect of an employed contributor remunerated otherwise than on a weekly basis) is made to or for the benefit of an employed contributor in respect of reckonable earnings of that contributor relating to an employment, a contribution shall not be payable by that employed contri". Reviewed. -/
theorem anchor_IeTax_prsiCredit : IeTax.prsiWeeklyFloor = 352 * 100 ∧ IeTax.prsiCreditTop = 424 * 100 ∧ IeTax.prsiCreditMax = 12 * 100 ∧ IeTax.prsiCreditBase = 35201 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2024_act43_print.txt (sha256 672bb0f0a5eeb065, offset 14210), in force: Finance Act 2024 (No. 43 of 2024) s. 3 ("As respects the year of assessment 2025 and subsequent years"), amending TCA 1997; not amended by Finance Act 2025 (No. 18 of 2025, enacted 23.12.2025: no amendment of ss. 15, 461, 462B, 466A, 472, 472AB); in force for 2026, TCA s. 15 Table (amounts and 20 % join in the number scanner; text_values: 40 only) (A3: the 2025 model IeTax holds the same figure; reviewed the text for 2026): "The first €44,000 20 per cent the standard rate The remainder 40 per cent the higher rate PART 2 Part of taxable income (1) Rate of tax (2) Description of rate (3) The first €48,000 20 per cent the standard rate The remainder 40 per cent the higher rate PART 3 Part of taxable income (1) Rate of tax (2) Description of rate (3) The first €53,000 20 per cent the standard rate The remainder 40 per cen". Reviewed. -/
theorem anchor_IeTax_bands : IeTax.bandSingle = 4400000 ∧ IeTax.bandSPCC = 4800000 ∧ IeTax.bandMarried = 5300000 ∧ IeTax.standardRate = 2000 ∧ IeTax.higherRate = 4000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2024_act43_print.txt (sha256 672bb0f0a5eeb065, offset 13976), in force: Finance Act 2024 (No. 43 of 2024) s. 3 ("As respects the year of assessment 2025 and subsequent years"), amending TCA 1997; not amended by Finance Act 2025 (No. 18 of 2025, enacted 23.12.2025: no amendment of ss. 15, 461, 462B, 466A, 472, 472AB); in force for 2026, TCA s. 15(3)(i) (A3: the 2025 model IeTax holds the same figure; reviewed the text for 2026): "in subsection (3)(i), by the substitution of “€35,000” for “€33,000”". Reviewed. -/
theorem anchor_IeTax_bandIncreaseCap : IeTax.bandIncreaseCap = 3500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2024_act43_print.txt (sha256 672bb0f0a5eeb065, offset 14635), in force: Finance Act 2024 (No. 43 of 2024) s. 3 ("As respects the year of assessment 2025 and subsequent years"), amending TCA 1997; not amended by Finance Act 2025 (No. 18 of 2025, enacted 23.12.2025: no amendment of ss. 15, 461, 462B, 466A, 472, 472AB); in force for 2026, TCA s. 461 (A3: the 2025 model IeTax holds the same figure; reviewed the text for 2026): "in section 461— (i) in paragraph (a), by the substitution of “€4,000” for “€3,750”, (ii) in paragraph (b), by the substitution of “€4,000” for “€3,750”, and (iii) in paragraph (c), by the substitution of “€2,000” for “€1,875”". Reviewed. -/
theorem anchor_IeTax_basicCredits : IeTax.basicCreditMarried = 400000 ∧ IeTax.basicCreditSingle = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2024_act43_print.txt (sha256 672bb0f0a5eeb065, offset 14866), in force: Finance Act 2024 (No. 43 of 2024) s. 3 ("As respects the year of assessment 2025 and subsequent years"), amending TCA 1997; not amended by Finance Act 2025 (No. 18 of 2025, enacted 23.12.2025: no amendment of ss. 15, 461, 462B, 466A, 472, 472AB); in force for 2026, TCA s. 462B(3) (A3: the 2025 model IeTax holds the same figure; reviewed the text for 2026): "in section 462B(3), by the substitution of “€1,900” for “€1,750”". Reviewed. -/
theorem anchor_IeTax_spcc : IeTax.spccCredit = 190000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2024_act43_print.txt (sha256 672bb0f0a5eeb065, offset 15070), in force: Finance Act 2024 (No. 43 of 2024) s. 3 ("As respects the year of assessment 2025 and subsequent years"), amending TCA 1997; not amended by Finance Act 2025 (No. 18 of 2025, enacted 23.12.2025: no amendment of ss. 15, 461, 462B, 466A, 472, 472AB); in force for 2026, TCA s. 466A(2) (A3: the 2025 model IeTax holds the same figure; reviewed the text for 2026): "in section 466A(2), by the substitution of “€1,950” for “€1,800”". Reviewed. -/
theorem anchor_IeTax_homeCarer : IeTax.homeCarerCredit = 195000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2024_act43_print.txt (sha256 672bb0f0a5eeb065, offset 15268), in force: Finance Act 2024 (No. 43 of 2024) s. 3 ("As respects the year of assessment 2025 and subsequent years"), amending TCA 1997; not amended by Finance Act 2025 (No. 18 of 2025, enacted 23.12.2025: no amendment of ss. 15, 461, 462B, 466A, 472, 472AB); in force for 2026, TCA s. 472(4) (A3: the 2025 model IeTax holds the same figure; reviewed the text for 2026): "in section 472(4), by the substitution of “€2,000” for “€1,875” in each place where it occurs". Reviewed. -/
theorem anchor_IeTax_employee : IeTax.employeeCredit = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2024_act43_print.txt (sha256 672bb0f0a5eeb065, offset 15371), in force: Finance Act 2024 (No. 43 of 2024) s. 3 ("As respects the year of assessment 2025 and subsequent years"), amending TCA 1997; not amended by Finance Act 2025 (No. 18 of 2025, enacted 23.12.2025: no amendment of ss. 15, 461, 462B, 466A, 472, 472AB); in force for 2026, TCA s. 472AB(2) (A3: the 2025 model IeTax holds the same figure; reviewed the text for 2026): "in section 472AB— (i) in subsection (2), by the substitution of “€2,000” for “€1,875” in each place where it occurs". Reviewed. -/
theorem anchor_IeTax_earned : IeTax.earnedIncomeCredit = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2024_act43_print.txt (sha256 672bb0f0a5eeb065, offset 13418), in force: Finance Act 2024 (No. 43 of 2024) s. 2(1)(b): Part 1 of the Table to TCA 1997 s. 531AN, for the year of assessment 2025 (text_values keep only the figures the checker reads apart in the table layout): "by the substitution of the following for Part 1 of the Table to that section: “Part 1 Part of aggregate income (1) Rate of universal social charge (2) The first €12,012 0.5 per cent The next €15,370 2 per cent The next €42,662 3 per cent The remainder 8 per cent ”. (2) Subsection (1) applies for the year of assessment 2025 and each subsequent year of assessment.". Reviewed. -/
theorem anchor_IeTax_usc_2025 : IeTax.usc1 = 12012 * 100 ∧ IeTax.usc2 = 15370 * 100 ∧ IeTax.usc3 = 42662 * 100 ∧ IeTax.uscSchedule = TaxKernel.Schedule.ofList [(0, 50), (12012 * 100, 2 * 100), ((12012 + 15370) * 100, 3 * 100), ((12012 + 15370 + 42662) * 100, 8 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revenue_tdm18d-00-01_20261212.txt (sha256 d251a5b5848ccc10, offset 6404), in force: Revenue Tax and Duty Manual Part 18D-00-01, para. 3 (TCA s. 531AM(2), unchanged in 2025 and 2026): "€13,000 p.a. [S531AM(2) TCA 1997].". Reviewed. -/
theorem anchor_IeTax_uscExempt : IeTax.uscExempt = 13000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revenue_tdm18d-00-01_20261212.txt (sha256 d251a5b5848ccc10, offset 8474), in force: Revenue TDM Part 18D-00-01, para. 4.1 (TCA s. 531AN(1) and Part 2 of the Table: aged 70 or over, income not over €60,000: 2 % above €12,012; in force in 2025): "In the case of an individual whose total income in the year does not exceed €60,000 and is either (i) aged 70 or over, or (ii) holds a full medical card, the 2% rate applies to all income over €12,012. [S531AN (1), (3) and Part 2 of Table TCA 1997].". Reviewed. -/
theorem anchor_IeTax_uscReduced : IeTax.uscReducedLimit = 60000 * 100 ∧ IeTax.uscReducedAge = 70 ∧ IeTax.uscReducedSchedule = TaxKernel.Schedule.ofList [(0, 50), (12012 * 100, 2 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revenue_tdm18d-00-01_20261212.txt (sha256 d251a5b5848ccc10, offset 10505), in force: Revenue TDM Part 18D-00-01, para. 4.3 (TCA s. 531AN(2)): "There is a surcharge of 3% on individuals whose non-PAYE income exceeds €100,000 in a year. As such, a rate of 11% applies to the non-PAYE income that exceeds €100,000 [S531AN(2) TCA 1997].". Reviewed. -/
theorem anchor_IeTax_uscSurcharge : IeTax.uscSurchargeFrom = 100000 * 100 ∧ IeTax.uscSurchargeRate = 3 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/swca2005_rev_20261211.txt (sha256 bb63e395d4f64832, offset 259658), in force: Social Welfare Consolidation Act 2005 s. 21(1)(a), Law Reform Commission revised act as of 2026-12-11: the self-employment contribution is the greater of the percentage of reckonable income or €650 (F180: substituted from 1.10.2024 by the Social Welfare (Miscellaneous Provisions) Act 2024 (24/2024) s. 5(b); so in force throughout 2025): "( a ) subject to F178 [ paragraphs (b) , (ea) ] and (f) , where in any contribution year a self-employed contributor has reckonable income there shall be payable by him or her a self-employment contribution which shall be the greater of an amount equal to F179 [ 4.35 per cent ] of the reckonable income or the amount of F180 [ € 650 ]". Reviewed. -/
theorem anchor_IeTax_prsiClassSMin_2025 : IeTax.prsiClassSMin = 650 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ie_si684_2010_20261212.txt (sha256 dd3e0322339524db, offset 9966), in force: S.I. No. 684 of 2010 art. 6 (in force 1.1.2011): art. 92 of S.I. No. 312 of 1996 (the amount prescribed under SWCA 2005 Sch. 1 Pt 3 para. 3, a self-employed person below it is an excepted contributor) is €5,000; the revised Act's annotations (E2108) list this instrument as the exercise of para. 3 and no later substitution of art. 92 (S.I. No. 347 of 2014 replaced art. 94 only): in force in 2025: "Prescribed level of income for excepted self-employed contributor. 6. Article 92 (amended by article 4 of the Social Welfare (Consolidated Contributions and Insurability) (Amendment) (No. 6) (Euro) Regulations, 2001 ( S.I. No. 613 of 2001 ) of the Principal Regulations is amended by substituting “€5,000” for “EUR 3,174”.". Reviewed. -/
theorem anchor_IeTax_prsiClassSThreshold_2025 : IeTax.prsiClassSThreshold = 5000 * 100 := by decide
