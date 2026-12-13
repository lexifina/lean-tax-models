import IeGlobal.Consumption
import IeGlobal.Other
import IeGlobal.Property
import IeGlobal.Wealth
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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revenue_tdm18d-00-01_20261212.txt (sha256 d251a5b5848ccc10, offset 6318), in force: Revenue Tax and Duty Manual (official tax administration statement of TCA 1997 as in force; A19 precedent for USC 2025): Part 18D-00-01 (last reviewed November 2026), s. 531AM(2): no USC where aggregate income does not exceed 13 000 EUR (2026): " All individuals are liable to pay USC if their gross income exceeds the threshold of €13,000 p.a. [S531AM(2) TCA 1997].". Reviewed. -/
theorem anchor_IeTax26_uscExempt_2026 : IeTax26.uscExempt = 13000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revenue_tdm18d-00-01_20261212.txt (sha256 d251a5b5848ccc10, offset 8474), in force: Revenue Tax and Duty Manual (official tax administration statement of TCA 1997 as in force; A19 precedent for USC 2025): Part 18D-00-01 (November 2026), s. 531AN(1): reduced rates for those aged 70+ (or full medical card) with income not over 60 000 EUR, in force to 2027 (531AN(4)): "In the case of an individual whose total income in the year does not exceed €60,000". Reviewed. -/
theorem anchor_IeTax26_uscReducedLimit_2026 : IeTax26.uscReducedLimit = 60000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revenue_tdm18d-00-01_20261212.txt (sha256 d251a5b5848ccc10, offset 10505), in force: Revenue Tax and Duty Manual (official tax administration statement of TCA 1997 as in force; A19 precedent for USC 2025): Part 18D-00-01 (November 2026), s. 531AN(2): 3 % surcharge on non-PAYE income above 100 000 EUR: "There is a surcharge of 3% on individuals whose non-PAYE income exceeds €100,000". Reviewed. -/
theorem anchor_IeTax26_uscSurchargeFrom_2026 : IeTax26.uscSurchargeFrom = 100000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revenue_tdm18d-00-01_20261212.txt (sha256 d251a5b5848ccc10, offset 10505), in force: Revenue Tax and Duty Manual (official tax administration statement of TCA 1997 as in force; A19 precedent for USC 2025): Part 18D-00-01 (November 2026), s. 531AN(2): surcharge 3 %: "There is a surcharge of 3% on individuals whose non-PAYE income exceeds €100,000". Reviewed. -/
theorem anchor_IeTax26_uscSurchargeRate_2026 : IeTax26.uscSurchargeRate = 3 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revenue_tdm07-01-18_20261212.txt (sha256 612c75098adaf112, offset 1684), in force: Revenue Tax and Duty Manual (official tax administration statement of TCA 1997 as in force; A19 precedent for USC 2025): Part 07-01-18 (last updated December 2025, after Finance Act 2025, which does not amend s. 188), s. 188 exemption limit for those aged 65+: single 18 000 EUR: "Single, widowed or a surviving civil partner €18,000". Reviewed. -/
theorem anchor_IeTax26_ageExemptSingle_2026 : IeTax26.ageExemptSingle = 18000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revenue_tdm07-01-18_20261212.txt (sha256 612c75098adaf112, offset 1737), in force: Revenue Tax and Duty Manual (official tax administration statement of TCA 1997 as in force; A19 precedent for USC 2025): Part 07-01-18 (December 2025), s. 188: married or civil partners 36 000 EUR: "Married or in a civil partnership €36,000". Reviewed. -/
theorem anchor_IeTax26_ageExemptMarried_2026 : IeTax26.ageExemptMarried = 36000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revenue_tdm07-01-18_20261212.txt (sha256 612c75098adaf112, offset 2133), in force: Revenue Tax and Duty Manual (official tax administration statement of TCA 1997 as in force; A19 precedent for USC 2025): Part 07-01-18 (December 2025), s. 188(4): +575 EUR for each of the first two children: "increased by €575 per child for the first two children and €830 for each child". Reviewed. -/
theorem anchor_IeTax26_ageExemptChild12_2026 : IeTax26.ageExemptChild12 = 575 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revenue_tdm07-01-18_20261212.txt (sha256 612c75098adaf112, offset 2133), in force: Revenue Tax and Duty Manual (official tax administration statement of TCA 1997 as in force; A19 precedent for USC 2025): Part 07-01-18 (December 2025), s. 188(4): +830 EUR for the third and each further child: "increased by €575 per child for the first two children and €830 for each child". Reviewed. -/
theorem anchor_IeTax26_ageExemptChild3_2026 : IeTax26.ageExemptChild3 = 830 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revenue_tdm07-01-18_20261212.txt (sha256 612c75098adaf112, offset 8704), in force: Revenue Tax and Duty Manual (official tax administration statement of TCA 1997 as in force; A19 precedent for USC 2025): Part 07-01-18 (December 2025), s. 188(5): marginal relief limits the tax to 40 % of the excess over the exemption limit: "Marginal relief restricts the maximum amount of tax payable to 40% of the amount". Reviewed. -/
theorem anchor_IeTax26_ageMarginalRate_2026 : IeTax26.ageMarginalRate = 40 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revenue_tdm15-01-29_20261212.txt (sha256 0e108ebf425732ae, offset 3159), in force: Revenue Tax and Duty Manual (official tax administration statement of TCA 1997 as in force; A19 precedent for USC 2025): Part 15-01-29 (last updated December 2024), s. 466A: full credit where the home carer's income does not exceed 7 200 EUR; Finance Act 2025 (law/fa2025_act18_print.txt) does not amend s. 466A, so 2026 as 2025: "To obtain the full credit the home carer’s income must not exceed €7,200 in". Reviewed. -/
theorem anchor_IeTax26_homeCarerIncomeLimit_2026 : IeTax26.homeCarerIncomeLimit = 7200 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revenue_tdm19-07-01_20261212.txt (sha256 99b1d94b19f48890, offset 639), in force: Revenue Tax and Duty Manual (official tax administration statement of TCA 1997 as in force; A19 precedent for USC 2025): Part 19-07-01 (last reviewed December 2024), s. 601: first 1 270 EUR of an individual's gains in a year exempt; Finance Act 2025 does not amend s. 601: "individual in respect of the first €1,270 of chargeable gains in any one year of". Reviewed. -/
theorem anchor_IeTax26_cgtExemption_2026 : IeTax26.cgtExemption = 1270 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/revenue_tdm08-04-12_20261212.txt (sha256 36a6042ab5671ae6, offset 4313), in force: Revenue Tax and Duty Manual (official tax administration statement of TCA 1997 as in force; A19 precedent for USC 2025): Part 08-04-12 (created June 2025), s. 256(1) appropriate tax 33 %; Finance Act 2025 amends s. 256(1) only in the definition of relevant deposit, so 2026 as 2025: "DIRT is deducted at the rate of 33%.". Reviewed. -/
theorem anchor_IeTax26_dirtRate_2026 : IeTax26.dirtRate = 33 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fr2026_no3_cgt_dail_20261006.txt (sha256 60059d82ea90668b, offset 591), in force: Financial Resolution No. 3 (Dáil Éireann, 6 October 2026, declared carried; statutory effect under the Provisional Collection of Taxes Act 1927), TCA 1997 s. 28(3): 31 % for disposals made on or after 7 October 2026, 33 % (FA 2013 s. 43) for disposals to 6 October 2026 (Revenue TDM Part 02-03-01a, Oct 2026); re-enacted in Finance (No. 2) Bill 2026 s. 41 as passed by the Dáil 25.11.2026 (law/fin2bill2026_b98b_dailpassed_20261125.txt); 33 % is the rate replaced, in force for 2026 disposals to 6.10.2026: "be amended, in subsection (3), by the substitution of “31 per cent” for “33 per cent”.". Reviewed.Q3. -/
theorem anchor_IeTax26_cgtRate_2026 : IeTax26.cgtRate = 33 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fr2026_no3_cgt_dail_20261006.txt (sha256 60059d82ea90668b, offset 517), in force: Financial Resolution No. 3 (Dáil Éireann, 6 October 2026, declared carried; statutory effect under the Provisional Collection of Taxes Act 1927), TCA 1997 s. 28(3): 31 % for disposals made on or after 7 October 2026, 33 % (FA 2013 s. 43) for disposals to 6 October 2026 (Revenue TDM Part 02-03-01a, Oct 2026); re-enacted in Finance (No. 2) Bill 2026 s. 41 as passed by the Dáil 25.11.2026 (law/fin2bill2026_b98b_dailpassed_20261125.txt): "(1) THAT section 28 of the Taxes Consolidation Act 1997 (No. 39 of 1997) be amended, in subsection (3), by the substitution of “31 per cent” for “33 per cent”. (2) THAT paragraph (1) of this Resolution shall have effect in respect of disposals of assets made on or after 7 October 2026.". Reviewed.Q3. -/
theorem anchor_IeTax26_cgtRateFrom7Oct2026 : IeTax26.cgtRateFrom7Oct2026 = 31 * 100 ∧ IeTax26.cgtRateCutover = "2026-10-07" := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ie_revenue_cat_thresholds_20261127.txt (sha256 a0bc367927695b90, offset 3103), in force: Revenue, CAT group thresholds (revenue.ie, published 7.10.2026, fetched 27.11.2026; copied by A25 from exchange/law/IE + ARCHIVE_INDEX; CATCA 2003 Sch. 2 Part 1 para. 1 group thresholds, para. 4 rate 33 %, example «Tax due @ 33%»): group A threshold 400,000 from 2.10.2024 to 6.10.2026 (the 2026 dated model switches to groupA2026 from 7.10.2026): "Applicable Tax -free thresholds amounts since 7 December 2011 Group A Group B Group C On or after 7 October 2026 €420,000 €44,000 €22,000 2 October 2024 - 6 October 2026 €400,000 €40,000 €20,000". Reviewed. -/
theorem anchor_IeGlobal_Wealth_groupA_a25 : IeGlobal.Wealth.groupA.allowance = 400000 ∧ IeGlobal.Wealth.groupA.sched = TaxKernel.Schedule.flat (33 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ie_revenue_cat_thresholds_20261127.txt (sha256 a0bc367927695b90, offset 3103), in force: Revenue, CAT group thresholds (revenue.ie, published 7.10.2026, fetched 27.11.2026; copied by A25 from exchange/law/IE + ARCHIVE_INDEX; CATCA 2003 Sch. 2 Part 1 para. 1 group thresholds, para. 4 rate 33 %, example «Tax due @ 33%»): group A threshold 420,000 on or after 7.10.2026: "Applicable Tax -free thresholds amounts since 7 December 2011 Group A Group B Group C On or after 7 October 2026 €420,000 €44,000 €22,000". Reviewed. -/
theorem anchor_IeGlobal_Wealth_groupA2026_a25 : IeGlobal.Wealth.groupA2026.allowance = 420000 ∧ IeGlobal.Wealth.groupA2026.sched = TaxKernel.Schedule.flat (33 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ie_revenue_cat_thresholds_20261127.txt (sha256 a0bc367927695b90, offset 3103), in force: Revenue, CAT group thresholds (revenue.ie, published 7.10.2026, fetched 27.11.2026; copied by A25 from exchange/law/IE + ARCHIVE_INDEX; CATCA 2003 Sch. 2 Part 1 para. 1 group thresholds, para. 4 rate 33 %, example «Tax due @ 33%»): group B threshold 40,000 from 2.10.2024 to 6.10.2026 (the 2026 dated model switches to groupB2026 from 7.10.2026): "Applicable Tax -free thresholds amounts since 7 December 2011 Group A Group B Group C On or after 7 October 2026 €420,000 €44,000 €22,000 2 October 2024 - 6 October 2026 €400,000 €40,000 €20,000". Reviewed. -/
theorem anchor_IeGlobal_Wealth_groupB_a25 : IeGlobal.Wealth.groupB.allowance = 40000 ∧ IeGlobal.Wealth.groupB.sched = TaxKernel.Schedule.flat (33 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ie_revenue_cat_thresholds_20261127.txt (sha256 a0bc367927695b90, offset 3103), in force: Revenue, CAT group thresholds (revenue.ie, published 7.10.2026, fetched 27.11.2026; copied by A25 from exchange/law/IE + ARCHIVE_INDEX; CATCA 2003 Sch. 2 Part 1 para. 1 group thresholds, para. 4 rate 33 %, example «Tax due @ 33%»): group B threshold 44,000 on or after 7.10.2026: "Applicable Tax -free thresholds amounts since 7 December 2011 Group A Group B Group C On or after 7 October 2026 €420,000 €44,000 €22,000". Reviewed. -/
theorem anchor_IeGlobal_Wealth_groupB2026_a25 : IeGlobal.Wealth.groupB2026.allowance = 44000 ∧ IeGlobal.Wealth.groupB2026.sched = TaxKernel.Schedule.flat (33 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ie_revenue_cat_thresholds_20261127.txt (sha256 a0bc367927695b90, offset 3103), in force: Revenue, CAT group thresholds (revenue.ie, published 7.10.2026, fetched 27.11.2026; copied by A25 from exchange/law/IE + ARCHIVE_INDEX; CATCA 2003 Sch. 2 Part 1 para. 1 group thresholds, para. 4 rate 33 %, example «Tax due @ 33%»): group C threshold 20,000 from 2.10.2024 to 6.10.2026 (the 2026 dated model switches to groupC2026 from 7.10.2026): "Applicable Tax -free thresholds amounts since 7 December 2011 Group A Group B Group C On or after 7 October 2026 €420,000 €44,000 €22,000 2 October 2024 - 6 October 2026 €400,000 €40,000 €20,000". Reviewed. -/
theorem anchor_IeGlobal_Wealth_groupC_a25 : IeGlobal.Wealth.groupC.allowance = 20000 ∧ IeGlobal.Wealth.groupC.sched = TaxKernel.Schedule.flat (33 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ie_revenue_cat_thresholds_20261127.txt (sha256 a0bc367927695b90, offset 3103), in force: Revenue, CAT group thresholds (revenue.ie, published 7.10.2026, fetched 27.11.2026; copied by A25 from exchange/law/IE + ARCHIVE_INDEX; CATCA 2003 Sch. 2 Part 1 para. 1 group thresholds, para. 4 rate 33 %, example «Tax due @ 33%»): group C threshold 22,000 on or after 7.10.2026: "Applicable Tax -free thresholds amounts since 7 December 2011 Group A Group B Group C On or after 7 October 2026 €420,000 €44,000 €22,000". Reviewed. -/
theorem anchor_IeGlobal_Wealth_groupC2026_a25 : IeGlobal.Wealth.groupC2026.allowance = 22000 ∧ IeGlobal.Wealth.groupC2026.sched = TaxKernel.Schedule.flat (33 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ie_revenue_tax_rates_bands_reliefs_2022-2026_20261127.txt (sha256 dfc6f04919bc203f, offset 5309), in force: Revenue, tax rates, bands and reliefs 2022-2026 (revenue.ie tax relief charts, published 1.1.2026, fetched 27.11.2026; copied by A25 from exchange/law/IE + ARCHIVE_INDEX): age tax credit 245 (single, widowed, surviving civil partner) and 490 (married or civil partnership) in every year 2022-2026 (TCA 1997 s. 464): "Age Tax Credit if single, widowed or surviving civil partner 245 245 245 245 245 Age Tax Credit if married or in a civil partnership 490 490 490 490 490". Reviewed. -/
theorem anchor_IeTax26_ageCreditSingle_a25 : IeTax26.ageCreditSingle = 245 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ie_revenue_tax_rates_bands_reliefs_2022-2026_20261127.txt (sha256 dfc6f04919bc203f, offset 5309), in force: Revenue, tax rates, bands and reliefs 2022-2026 (revenue.ie tax relief charts, published 1.1.2026, fetched 27.11.2026; copied by A25 from exchange/law/IE + ARCHIVE_INDEX): age tax credit 245 (single, widowed, surviving civil partner) and 490 (married or civil partnership) in every year 2022-2026 (TCA 1997 s. 464): "Age Tax Credit if single, widowed or surviving civil partner 245 245 245 245 245 Age Tax Credit if married or in a civil partnership 490 490 490 490 490". Reviewed. -/
theorem anchor_IeTax26_ageCreditMarried_a25 : IeTax26.ageCreditMarried = 490 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/swca2005_rev_20261211.txt (sha256 bb63e395d4f64832, offset 1591581), in force: Social Welfare Consolidation Act 2005, revised act (Law Reform Commission) updated to 11.12.2026, in force 2026, s. 221 (1): "a qualified person shall be paid a monthly benefit of F1224 [ € 140 ]" -- text 140 x 100 = 14000. Reviewed. -/
theorem anchor_IeTax26_childBenefitMonthly : IeTax26.childBenefitMonthly = 14000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/swca2005_rev_20261211.txt (sha256 bb63e395d4f64832, offset 1637571), in force: Social Welfare Consolidation Act 2005, revised act (Law Reform Commission) updated to 11.12.2026, in force 2026, s. 229 (1): "shall be 60 per cent of the amount by which the weekly family income is less than" -- text 60 x 100 = 6000. Reviewed. -/
theorem anchor_IeTax26_wfpRate : IeTax26.wfpRate = 6000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/swca2005_rev_20261211.txt (sha256 bb63e395d4f64832, offset 181011), in force: Social Welfare Consolidation Act 2005, revised act (Law Reform Commission) updated to 11.12.2026, in force 2026, s. 13 (2) (b): "difference between € 12 and one-sixth of the difference between the reckonable earnings of that contributor and € 352.01" -- text 352.01 x 100 = 35201. Reviewed. -/
theorem anchor_IeTax26_prsiCreditBase : IeTax26.prsiCreditBase = 35201 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/swca2005_rev_20261211.txt (sha256 bb63e395d4f64832, offset 251387), in force: Social Welfare Consolidation Act 2005, revised act (Law Reform Commission) updated to 11.12.2026, in force 2026, s. 21 (1) (a): "( a ) subject to F178 [ paragraphs (b) , (ea) ] and (f) , where in any contribution year a self-employed contributor has reckonable income there shall be payable by him or her a self-employment contribution which shall be the greater of an amount equal to F179 [ 4.35 per cent ] of the reckonable income or the amount of F180 [ € 650 ]" -- text 650 x 100 = 65000. Reviewed. -/
theorem anchor_IeTax26_prsiClassSMin : IeTax26.prsiClassSMin = 65000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ie_si684_2010_20261212.txt (sha256 dd3e0322339524db, offset 9751), in force: S.I. No. 684 of 2010 art. 6 substituting art. 92 of S.I. 312/1996 (excepted self-employed contributor), in force 2026: "Article 92 (amended by article 4 of the Social Welfare (Consolidated Contributions and Insurability) (Amendment) (No. 6) (Euro) Regulations, 2001 ( S.I. No. 613 of 2001 ) of the Principal Regulations is amended by substituting “€5,000” for “EUR 3,174”." -- text 5000 x 100 = 500000. Reviewed. -/
theorem anchor_IeTax26_prsiClassSThreshold : IeTax26.prsiClassSThreshold = 500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fedva1952_rev.txt (sha256 6f67200b7a0547e0, offset 86989), in force: Finance (Excise Duties) (Vehicles) Act 1952 Sch. Part I para. 3, LRC Revised Act updated to 1 June 2026 (in force 2026) para (o); whole euro per year: "(I) of 0 grams per kilometre, € 120 (II) exceeding 0 grams per kilometre but not exceeding 50 grams per kilometre, € 140 (III) exceeding 50 grams per kilometre but not exceeding 80 grams per kilometre, € 150 (IV) exceeding 80 grams per kilometre but not exceeding 90 grams per kilometre, € 160 (V) exceeding 90 grams per kilometre but not exceeding 100 grams per kilometre, € 170 (VI) exceeding 100 g". Reviewed. -/
theorem anchor_IeGlobal_Other_p10ieO_o3 : [0, 50, 80, 90, 100, 110, 120, 130, 140, 150, 160, 170, 190, 200, 225, 226, 1, 51, 81, 91, 101, 111, 121, 131, 141, 151, 161, 171, 191, 201].map IeGlobal.Other.p10ieO.amount = [120, 140, 150, 160, 170, 180, 190, 200, 210, 270, 280, 420, 600, 790, 1250, 2400, 140, 150, 160, 170, 180, 190, 200, 210, 270, 280, 420, 600, 790, 1250] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fedva1952_rev.txt (sha256 6f67200b7a0547e0, offset 73766), in force: Finance (Excise Duties) (Vehicles) Act 1952 Sch. Part I para. 3, LRC Revised Act updated to 1 June 2026 (in force 2026) para (d); whole euro per year: "(I) of 0 grams per kilometre, € 120 (II) exceeding 0 grams per kilometre but not exceeding 80 grams per kilometre, € 170 (III) exceeding 80 grams per kilometre but not exceeding 100 grams per kilometre, € 180 (IV) exceeding 100 grams per kilometre but not exceeding 110 grams per kilometre, € 190 (V) exceeding 110 grams per kilometre but not exceeding 120 grams per kilometre, € 200 (VI) exceeding 1". Reviewed. -/
theorem anchor_IeGlobal_Other_p10ieD_o3 : [0, 80, 100, 110, 120, 130, 140, 155, 170, 190, 225, 226, 1, 81, 101, 111, 121, 131, 141, 156, 171, 191].map IeGlobal.Other.p10ieD.amount = [120, 170, 180, 190, 200, 270, 280, 400, 600, 790, 1250, 2400, 170, 180, 190, 200, 270, 280, 400, 600, 790, 1250] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sdca_nfg2025_schedules.txt (sha256 778b504a512cfe9f, offset 8954), in force: SDCA 1999 Sch. 1 CONVEYANCE or TRANSFER on sale, as printed in Revenue Notes for Guidance SDCA (amended up to Finance Act 2025); Revenue guidance text, not the Act itself; in force 2026: "the standard rates of Stamp Duty are: • 1% where the consideration does not exceed €1 million, • 2% on any consideration exceeding €1 million up to €1.5 million, and • 6% on any consideration exceeding €1.5 million.". Reviewed. -/
theorem anchor_IeGlobal_Property_p6ieSdRes_o3 : IeGlobal.Property.p6ieSdRes.sched = TaxKernel.Schedule.ofList [(0, 100), (1000000, 200), (1500000, 600)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sdca_nfg2025_schedules.txt (sha256 778b504a512cfe9f, offset 9532), in force: SDCA 1999 Sch. 1 CONVEYANCE or TRANSFER on sale, as printed in Revenue Notes for Guidance SDCA (amended up to Finance Act 2025); Revenue guidance text, not the Act itself; in force 2026: "Where the consideration is attributable to non-residential property,4 Stamp Duty is chargeable at 7.5% on any consideration.". Reviewed. -/
theorem anchor_IeGlobal_Property_p6ieSdNonRes_o3 : IeGlobal.Property.p6ieSdNonRes.sched = TaxKernel.Schedule.flat 750 := by decide
