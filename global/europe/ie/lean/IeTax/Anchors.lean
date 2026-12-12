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
