import IeGlobal.Consumption
import IeGlobal.Y2026.Excise
import IeGlobal.Y2026.Pit.Model
import IeGlobal.Y2026.Pit.Params
import IeGlobal.Y2026.Property
import IeGlobal.Y2026.Vat

/-!
# IeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2025_act18_print.txt (sha256 63f7b2adf11deb3e, offset 206066), in force: Finance Act 2025 (No. 18 of 2025) s. 71 (VATCA s. 46(1)(cb)), from 1 July 2026; standard 23 % and 13.5 % unchanged (VATCA s. 46(1)(a), (c)): "Section 46(1) of the Principal Act is amended, with effect from 1 July 2026, by the substitution of the following paragraph for paragraph (cb): “(cb) 9 per cent in relation to goods or services of a kind specified in paragraphs 3(1), 3(3) and 13(3) of Schedule 3". Reviewed. -/
theorem anchor_IeGlobal_Y2026_Vat_vatFromJuly : IeGlobal.Y2026.Vat.vatFromJuly.reduced2 = 900 ∧ IeGlobal.Y2026.Vat.vatFromJuly.rateOf .restaurants = 900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2024_act43_print.txt (sha256 672bb0f0a5eeb065, offset 14210), in force: Finance Act 2024 (No. 43 of 2024) s. 3 ("As respects the year of assessment 2025 and subsequent years"), amending TCA 1997; not amended by Finance Act 2025 (No. 18 of 2025, enacted 23.12.2025: no amendment of ss. 15, 461, 462B, 466A, 472, 472AB); in force for 2026, TCA s. 15 Table (amounts and 20 % join in the number scanner; text_values: 40 only): "The first €44,000 20 per cent the standard rate The remainder 40 per cent the higher rate PART 2 Part of taxable income (1) Rate of tax (2) Description of rate (3) The first €48,000 20 per cent the standard rate The remainder 40 per cent the higher rate PART 3 Part of taxable income (1) Rate of tax (2) Description of rate (3) The first €53,000 20 per cent the standard rate The remainder 40 per cen". Reviewed. -/
theorem anchor_IeTax26_yp2026_bands : IeTax26.yp2026.bandSingle = 4400000 ∧ IeTax26.yp2026.bandSPCC = 4800000 ∧ IeTax26.yp2026.bandMarried = 5300000 ∧ IeTax26.standardRate = 2000 ∧ IeTax26.higherRate = 4000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2024_act43_print.txt (sha256 672bb0f0a5eeb065, offset 13976), in force: Finance Act 2024 (No. 43 of 2024) s. 3 ("As respects the year of assessment 2025 and subsequent years"), amending TCA 1997; not amended by Finance Act 2025 (No. 18 of 2025, enacted 23.12.2025: no amendment of ss. 15, 461, 462B, 466A, 472, 472AB); in force for 2026, TCA s. 15(3)(i): "in subsection (3)(i), by the substitution of “€35,000” for “€33,000”". Reviewed. -/
theorem anchor_IeTax26_yp2026_bandIncreaseCap : IeTax26.yp2026.bandIncreaseCap = 3500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2024_act43_print.txt (sha256 672bb0f0a5eeb065, offset 14635), in force: Finance Act 2024 (No. 43 of 2024) s. 3 ("As respects the year of assessment 2025 and subsequent years"), amending TCA 1997; not amended by Finance Act 2025 (No. 18 of 2025, enacted 23.12.2025: no amendment of ss. 15, 461, 462B, 466A, 472, 472AB); in force for 2026, TCA s. 461: "in section 461— (i) in paragraph (a), by the substitution of “€4,000” for “€3,750”, (ii) in paragraph (b), by the substitution of “€4,000” for “€3,750”, and (iii) in paragraph (c), by the substitution of “€2,000” for “€1,875”". Reviewed. -/
theorem anchor_IeTax26_yp2026_basicCredits : IeTax26.yp2026.basicCreditMarried = 400000 ∧ IeTax26.yp2026.basicCreditSingle = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2024_act43_print.txt (sha256 672bb0f0a5eeb065, offset 14866), in force: Finance Act 2024 (No. 43 of 2024) s. 3 ("As respects the year of assessment 2025 and subsequent years"), amending TCA 1997; not amended by Finance Act 2025 (No. 18 of 2025, enacted 23.12.2025: no amendment of ss. 15, 461, 462B, 466A, 472, 472AB); in force for 2026, TCA s. 462B(3): "in section 462B(3), by the substitution of “€1,900” for “€1,750”". Reviewed. -/
theorem anchor_IeTax26_yp2026_spcc : IeTax26.yp2026.spccCredit = 190000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2024_act43_print.txt (sha256 672bb0f0a5eeb065, offset 15070), in force: Finance Act 2024 (No. 43 of 2024) s. 3 ("As respects the year of assessment 2025 and subsequent years"), amending TCA 1997; not amended by Finance Act 2025 (No. 18 of 2025, enacted 23.12.2025: no amendment of ss. 15, 461, 462B, 466A, 472, 472AB); in force for 2026, TCA s. 466A(2): "in section 466A(2), by the substitution of “€1,950” for “€1,800”". Reviewed. -/
theorem anchor_IeTax26_yp2026_homeCarer : IeTax26.yp2026.homeCarerCredit = 195000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2024_act43_print.txt (sha256 672bb0f0a5eeb065, offset 15268), in force: Finance Act 2024 (No. 43 of 2024) s. 3 ("As respects the year of assessment 2025 and subsequent years"), amending TCA 1997; not amended by Finance Act 2025 (No. 18 of 2025, enacted 23.12.2025: no amendment of ss. 15, 461, 462B, 466A, 472, 472AB); in force for 2026, TCA s. 472(4): "in section 472(4), by the substitution of “€2,000” for “€1,875” in each place where it occurs". Reviewed. -/
theorem anchor_IeTax26_yp2026_employee : IeTax26.yp2026.employeeCredit = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2024_act43_print.txt (sha256 672bb0f0a5eeb065, offset 15371), in force: Finance Act 2024 (No. 43 of 2024) s. 3 ("As respects the year of assessment 2025 and subsequent years"), amending TCA 1997; not amended by Finance Act 2025 (No. 18 of 2025, enacted 23.12.2025: no amendment of ss. 15, 461, 462B, 466A, 472, 472AB); in force for 2026, TCA s. 472AB(2): "in section 472AB— (i) in subsection (2), by the substitution of “€2,000” for “€1,875” in each place where it occurs". Reviewed. -/
theorem anchor_IeTax26_yp2026_earned : IeTax26.yp2026.earnedIncomeCredit = 200000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2025_act18_print.txt (sha256 63f7b2adf11deb3e, offset 12739), in force: Finance Act 2025 (No. 18 of 2025) s. 2 (TCA s. 531AN), "applies for the year of assessment 2026", Table Part 1 (band amounts join their rates in the number scanner; text_values: 8 only): "The first €12,012 0.5 per cent The next €16,688 2 per cent The next €41,344 3 per cent The remainder 8 per cent". Reviewed. -/
theorem anchor_IeTax26_yp2026_usc : IeTax26.yp2026.uscSchedule = TaxKernel.Schedule.ofList [(0, 50), (1201200, 200), (1201200 + 1668800, 300), (1201200 + 1668800 + 4134400, 800)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2025_act18_print.txt (sha256 63f7b2adf11deb3e, offset 12448), in force: Finance Act 2025 (No. 18 of 2025) s. 2 (TCA s. 531AN), "applies for the year of assessment 2026", s. 531AN(3): the medical-card / 70+ 2 % cap starts at the end of the 2 % band: "in subsection (3), by the substitution of “€28,700” for “€27,382”". Reviewed. -/
theorem anchor_IeTax26_yp2026_usc_medical : IeTax26.yp2026.usc1 + IeTax26.yp2026.usc2 = 2870000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/swmpa2024_act24_print.txt (sha256 141fd880f9e04383, offset 6632), in force: Social Welfare (Miscellaneous Provisions) Act 2024 (No. 24 of 2024) s. 3 and Table item 1 (SWCA s. 13(2)(b)(ii)): column (5) from 1 October 2025, column (6) from 1 October 2026: "1. Section 13(2)(b)(ii) “4 per cent” “4.1 per cent” “4.2 per cent” “4.35 per cent” “4.5 per cent” “4.7 per cent”". Reviewed. -/
theorem anchor_IeTax26_yp2026_prsi : IeTax26.yp2026.prsiRate1 = 420 ∧ IeTax26.yp2026.prsiRate2 = 435 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/swa2025_act19_print.txt (sha256 ac79f9fd805d382f, offset 8096), in force: Social Welfare Act 2025 (No. 19 of 2025) s. 9(1), substituting SWCA s. 228, in operation 1 January 2026: "(a) in the case of a family which includes only 1 child, €765, (b) in the case of a family which includes 2 children, €866, (c) in the case of a family which includes 3 children, €967, (d) in the case of a family which includes 4 children, €1,058, (e) in the case of a family which includes 5 children, €1,184, (f) in the case of a family which includes 6 children, €1,300, (g) in the case of a famil". Reviewed. -/
theorem anchor_IeTax26_yp2026_wfp : IeTax26.yp2026.wfpThreshold 1 = 76500 ∧ IeTax26.yp2026.wfpThreshold 2 = 86600 ∧ IeTax26.yp2026.wfpThreshold 3 = 96700 ∧ IeTax26.yp2026.wfpThreshold 4 = 105800 ∧ IeTax26.yp2026.wfpThreshold 5 = 118400 ∧ IeTax26.yp2026.wfpThreshold 6 = 130000 ∧ IeTax26.yp2026.wfpThreshold 7 = 143600 ∧ IeTax26.yp2026.wfpThreshold 8 = 153200 ∧ IeTax26.yp2026.wfpThreshold 12 = 153200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/swca2005_rev_20261211.txt (sha256 bb63e395d4f64832, offset 180528), in force: Social Welfare Consolidation Act 2005, LRC revised act updated to 1 October 2026, s. 13(2)(b): "where in any contribution week a payment of more than € 352 and not exceeding € 424 is made". Reviewed. -/
theorem anchor_IeTax26_prsiCredit : IeTax26.prsiWeeklyFloor = 35200 ∧ IeTax26.prsiCreditTop = 42400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/swca2005_rev_20261211.txt (sha256 bb63e395d4f64832, offset 180528), in force: Social Welfare Consolidation Act 2005, Law Reform Commission revised act (to 1.10.2026), s. 13(2)(b) and (db): no contribution at or below 352 EUR, credit 12 EUR less 1/6 of the excess over 352,01 up to 424 EUR (rate 4.35 % from 1.10.2026; 4.2 % before): "where in any contribution week a payment of more than € 352 and not exceeding € 424 is made to or for the benefit of an employed contributor in respect of reckonable earnings of that employed contributor — (i) a contribution shall be payable by the employed contributor, and (ii) the rate at which that contribution shall be payable shall be the rate of F109 [ 4.35 per cent ] of the amount of the re". Reviewed. -/
theorem anchor_IeTax26_prsiWeekX : IeTax26.prsiWeekX 435 35200 = 0 ∧ IeTax26.prsiWeekX 435 35201 = 6 * 435 * 35201 - 60000 * 1200 ∧ IeTax26.prsiWeekX 435 42500 = 6 * 435 * 42500 ∧ IeTax26.prsiWeekX 420 42500 = 6 * 420 * 42500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2025_act18_print.txt (sha256 63f7b2adf11deb3e, offset 192647), in force: Finance Act 2025 (No. 18 of 2025) s. 56, FA 2005 Sch. 2 as substituted (8.10.2025 to 6.10.2026): "€483.50 per thousand together with an amount equal to 8.78 per cent of the price at which the cigarettes are sold by retail, or (b) €533.99 per thousand". Reviewed. -/
theorem anchor_IeGlobal_Y2026_Excise_cigaretteDue2026PreNum : IeGlobal.Y2026.Excise.cigaretteDue2026PreNum { good := .cigarettes, quantity := 1000, amount := 0 } = 1000 * 53399 * 10000 ∧ IeGlobal.Y2026.Excise.cigaretteDue2026PreNum { good := .cigarettes, quantity := 1000, amount := 1 } = 1000 * 48350 * 10000 + 878 * 100000 * 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vatca_rev.txt (sha256 295c3a15d96dde19, offset 28289), in force: VAT Consolidation Act 2010, Law Reform Commission revised act (fetched 21 Nov 2026), s. 2(1) goods threshold (Finance Act 2024, from 1.1.2025): "“goods threshold” means F9 [ €85,000 ]". Reviewed. -/
theorem anchor_IeGlobal_Y2026_Vat_vat26 : IeGlobal.Y2026.Vat.vat26.periods.map (·.vat.threshold) = [85000, 85000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vatca46_gl_20260701.txt (sha256 e3b37de7788c4026, offset 295), in force: Value-Added Tax Consolidation Act 2010 s. 46(1)(a), (c), (ca), LRC revised text as amended by Finance Act 2025 with effect from 2026-07-01 (Global law ireland-law@55b89e0f, https://revisedacts.lawreform.ie/eli/2010/act/31/revised/en/html); the July 2026 hospitality change is modelled separately in Y2026/Vat.lean: "(a) subject to subsection (1A), 23 per cent of the amount on which tax is chargeable other than in relation to goods or services on which tax is chargeable at any of the rates specified in paragraphs (b), (c), (ca), (caa), (cab), (cac), (cb) and (d); (b) zero per cent of the amount on which tax is chargeable in relation to goods in the circumstances specified in paragraphs 1(1) to (3), 3(1) and (3". Reviewed. -/
theorem anchor_A11_IeGlobal_Consumption_vat_rates : IeGlobal.Consumption.vat.standard = 23 * 100 ∧ IeGlobal.Consumption.vat.reduced = 135 * 10 ∧ IeGlobal.Consumption.vat.reduced2 = 9 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vatca2_gl_20260801.txt (sha256 298d7158fb90e3fb, offset 8932), in force: VATCA 2010 s. 2(1) definition, LRC revised text updated to 2026-08-01 (ireland-law@ee6d18d9); the 'services threshold' is €42,500 (same section); model threshold in whole euro: "“goods threshold” means €85,000;". Reviewed. -/
theorem anchor_A11_IeGlobal_Consumption_vat_threshold : IeGlobal.Consumption.vat.threshold = 85000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lpt17_gl_20260507.txt (sha256 f62e5e4d314be1bc, offset 2483), in force: Finance (Local Property Tax) Act 2012 s. 17 and its Table, LRC revised text updated to 2026-05-07 (ireland-law@f2054703, https://revisedacts.lawreform.ie/eli/2012/act/52/revised/en/html): band 1 EUR 95, band 2 EUR 235 (s. 17(2)-(3)); bands 3-11 = mid-point x 0.000906, bands 12-19 = 1 260 000 x 0.000906 + (mid-point - 1 260 000) x 0.0025 (s. 17(4)-(5)). The Act prints no rounding; the theorem checks every band limit, bands 1-2 exactly, and each published band 3-19 amount within one euro of the statutory formula: "TABLE Band number Valuation band Mid-point of valuation band (1) (2) (3) 1 1-240,000 - 2 240,001-315,000 - 3 315,001-420,000 367,500 4 420,001-525,000 472,500 5 525,001-630,000 577,500 6 630,001-735,000 682,500 7 735,001-840,000 787,500 8 840,001-945,000 892,500 9 945,001-1,050,000 997,500 10 1,050,001-1,155,000 1,102,500 11 1,155,001-1,260,000 1,207,500 12 1,260,001-1,365,000 1,312,500 13 1,365,0". Reviewed. -/
theorem anchor_A11_IeGlobal_Y2026_publishedBands : IeGlobal.Y2026.Property.publishedBands.map Prod.fst = [240000, 315000, 420000, 525000, 630000, 735000, 840000, 945000, 1050000, 1155000, 1260000, 1365000, 1470000, 1575000, 1680000, 1785000, 1890000, 1995000, 2100000] ∧ (IeGlobal.Y2026.Property.publishedBands.take 2).map Prod.snd = [95, 235] ∧ ((IeGlobal.Y2026.Property.publishedBands.drop 2).zip [367500, 472500, 577500, 682500, 787500, 892500, 997500, 1102500, 1207500, 1312500, 1417500, 1522500, 1627500, 1732500, 1837500, 1942500, 2047500]).all (fun p => decide ((p.1.2 * 1000000 - (if p.2 ≤ 1260000 then p.2 * 906 else 1260000 * 906 + (p.2 - 1260000) * 2500)).natAbs < 1000000)) = true := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lpt17_gl_20260507.txt (sha256 f62e5e4d314be1bc, offset 2012), in force: Finance (Local Property Tax) Act 2012 s. 17(6) (ireland-law@f2054703, revised to 2026-05-07); value 2 200 000: 1 141,56 + 2 100 + 300 = 3 541,56, whole euro down: "A=(B*C)+[(D-B)*E]+(F*G) where B is €1,260,000, C is 0.000906, D is €2,100,000, E is 0.0025, F is that part of the chargeable value of the property that exceeds €2,100,000, and G is 0.003.". Reviewed. -/
theorem anchor_A11_IeGlobal_Y2026_basic_above : IeGlobal.Y2026.Property.basic 2200000 = (1260000 * 906 + (2100000 - 1260000) * 2500 + (2200000 - 2100000) * 3000) / 1000000 := by decide
