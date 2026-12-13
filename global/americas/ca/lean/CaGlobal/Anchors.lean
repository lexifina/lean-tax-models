import CaGlobal.BcTransfer
import CaGlobal.Consumption
import CaGlobal.Corporate
import CaGlobal.Cover
import CaGlobal.MinimumTax
import CaGlobal.Social
import CaGlobal.Transfers
import CaGlobal.Y2026.Pit.Params
import CaGlobal.Y2026.Req03QuebecAbatement
import CaGlobal.Y2026.Req84NsIndexation
import CaGlobal.Y2Estate22

/-!
# CaGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_s117_20261211.txt (sha256 e40835395d6a0518, offset 1636), in force: Income Tax Act s. 117(2), Justice Canada consolidation current to 2026-11-29 (last amended 2026-06-18; 14 % from 2026, S.C. 2026, c. 2); the printed amounts are indexed by s. 117.1 (2026 factor 1.020, CRA indexation page; the factor is not printed in the Act) and rounded to the dollar (s. 117.1(3)): "(a) 14% of the amount taxable, if the amount taxable is equal to or less than the amount determined for the taxation year in respect of $57,375; (b) if the amount taxable is greater than $57,375, but is equal to or less than $114,750, the maximum amount determinable in respect of the taxation year under paragraph (a), plus 20.5% of the amount by which the amount taxable exceeds $57,375 for the yea". Reviewed. -/
theorem anchor_CaTax26_y2026_fedSchedule : CaTax26.y2026.fedSchedule = TaxKernel.Schedule.ofList [(0, 1400), (((57375 * 1020 + 500) / 1000) * 100, 2050), (((114750 * 1020 + 500) / 1000) * 100, 2600), (((177882 * 1020 + 500) / 1000) * 100, 2900), (((253414 * 1020 + 500) / 1000) * 100, 3300)] ∧ CaTax26.y2026.lowRate = 1400 ∧ CaTax26.y2026.topThreshold = ((253414 * 1020 + 500) / 1000) * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_01_26e_rev2605.txt (sha256 bc906d826c747125, offset 52862), in force: CRA T4127(E) Rev. 26 (26/05) (revised edition, effective 2026-01-01), factor K2Q: QPP base employee rate 0.0530 of 6.30 % total; the first edition Rev. 26 (25/11) printed 0.0540 / 6.40 %, so the revised figure is used: "K2Q = [(0.14 × (0.0530 × (I1 – $3,500.00)". Reviewed. -/
theorem anchor_O7_qppBaseRate26 : CaGlobal.Y2026.Req03QuebecAbatement.qppBaseRate26 = 530 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/C-8.txt (sha256 d185d007aca66508, offset 96100), in force: Canada Pension Plan s. 20(2), Justice Laws consolidated text saved by A1/A2 (in force 2026): "For each year after 1997 the amount of a Year’s Basic Exemption is $3,500.". Reviewed. -/
theorem anchor_CaTax26_cppYbe : CaTax26.cppYbe = 3500 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/on_07t11.txt (sha256 37b032d8b3d21354, offset 114210), in force: Taxation Act, 2007 (Ontario) s. 8 (LIFT credit), e-Laws consolidated text dateFrom 2026-07-01: "“D” is the lesser of, (a) $875, and (b) the lowest tax rate for the year multiplied by the individual’s employment income for the year". Reviewed. -/
theorem anchor_CaTax26_liftMax : CaTax26.liftMax = 875 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/on_07t11.txt (sha256 37b032d8b3d21354, offset 114442), in force: Taxation Act, 2007 (Ontario) s. 8 (LIFT credit), e-Laws consolidated text dateFrom 2026-07-01: "personal adjusted income for the year exceeds $32,500". Reviewed. -/
theorem anchor_CaTax26_liftPersonal : CaTax26.liftPersonal = 32500 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/on_07t11.txt (sha256 37b032d8b3d21354, offset 114551), in force: Taxation Act, 2007 (Ontario) s. 8 (LIFT credit), e-Laws consolidated text dateFrom 2026-07-01: "adjusted income for the year exceeds $65,000". Reviewed. -/
theorem anchor_CaTax26_liftFamily : CaTax26.liftFamily = 65000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/on_07t11.txt (sha256 37b032d8b3d21354, offset 39037), in force: Taxation Act, 2007 (Ontario), e-Laws consolidated text dateFrom 2026-07-01; s. 3 (1) brackets above $150 000 and $220 000 (not indexed); the 2026 indexed lower brackets 53 891 / 107 785 are the arguments (y2026): "for the year by the amount by which the individual’s tax base for the year exceeds $150,000 and does not exceed $220,000.". Reviewed. -/
theorem anchor_CaTax26_onSched : CaTax26.onSched 53891 107785 = TaxKernel.Schedule.ofList [(0, 505), (53891 * 100, 915), (107785 * 100, 1116), (150000 * 100, 1216), (220000 * 100, 1316)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_fulltext_20261211.txt (sha256 d276363266072fdd, offset 3619576), in force: Income Tax Act (Canada), Justice Laws consolidated full text fetched 2026-12-11; s. 122.61(1) (first phase-out rates, not indexed): "(i) only one qualified dependant, 7% of the person’s adjusted income for the year in excess of $30,000, (ii) only two qualified dependants, 13.5% of the person’s adjusted income for the year in excess of $30,000, (iii) only three qualified dependants, 19% of the person’s adjusted income for the year in excess of $30,000, or (iv) more than three qualified dependants, 23% of the person’s adjusted in". Reviewed. -/
theorem anchor_CaTax26_ccbRate1 : CaTax26.ccbRate1 0 = 0 ∧ CaTax26.ccbRate1 1 = 7 * 100 ∧ CaTax26.ccbRate1 2 = 135 * 10 ∧ CaTax26.ccbRate1 3 = 19 * 100 ∧ CaTax26.ccbRate1 4 = 23 * 100 ∧ CaTax26.ccbRate1 6 = 23 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_fulltext_20261211.txt (sha256 d276363266072fdd, offset 3644197), in force: Income Tax Act (Canada), Justice Laws consolidated full text fetched 2026-12-11; s. 122.7(2) (not indexed): "27% of the amount, if any, by which the individual’s working income for the taxation year exceeds $3,000". Reviewed. -/
theorem anchor_CaTax26_cwbWorkThreshold : CaTax26.cwbWorkThreshold = 3000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/on_07t11.txt (sha256 37b032d8b3d21354, offset 129174), in force: Taxation Act, 2007 (Ontario) s. 24 (2) paras. 1-5 (not indexed), e-Laws consolidated text dateFrom 2026-07-01; para. 6 (above $200,000: $750 + 25 % to $900) is outside this snippet: "1. If the individual’s combined income for the year does not exceed $20,000, the individual’s Ontario Health Premium for the year is nil. 2. If the individual’s combined income for the year exceeds $20,000 but does not exceed $36,000, the individual’s Ontario Health Premium for the year is the amount calculated using the formula, 0.06 × A in which, “A” is the lesser of $5,000 and the amount of the". Reviewed. -/
theorem anchor_CaTax26_ohp : CaTax26.ohp (20000 * 100) = 0 ∧ CaTax26.ohp (25000 * 100) = 6 * 5000 ∧ CaTax26.ohp (30000 * 100) = 6 * 5000 ∧ CaTax26.ohp (37000 * 100) = (300 + 6 * 1000 / 100) * 100 ∧ CaTax26.ohp (48600 * 100) = (450 + 25 * 600 / 100) * 100 ∧ CaTax26.ohp (72400 * 100) = (600 + 25 * 400 / 100) * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_122nd_20260101.txt (sha256 a0bf6e4647e7bf27, offset 95650), in force: CRA T4127 Payroll Deductions Formulas, 122nd edition (effective 1 January 2026), official CRA publication saved by A4 (an archived copy of canada.ca), text by pdftotext; Table "QPIP rates and amounts" (2026 maximum insurable earnings 103 000 $): "QC 103,000.00 0.00455 0.00636 0.00808". Reviewed. -/
theorem anchor_CaGlobal_Y2026_Req03QuebecAbatement_qpipMie26 : CaGlobal.Y2026.Req03QuebecAbatement.qpipMie26 = 103000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_122nd_20260101.txt (sha256 a0bf6e4647e7bf27, offset 91443), in force: CRA T4127 Payroll Deductions Formulas, 122nd edition (effective 1 January 2026), official CRA publication saved by A4 (an archived copy of canada.ca), text by pdftotext; Table 8.1 2026 Nova Scotia brackets and rates (indexed from 2025) (mode .published, the indexation CRA applied): "A 0 30,995 61,991 97,417 157,124 NS V 0.0879 0.1495 0.1667 0.1750 0.2100". Reviewed. -/
theorem anchor_CaGlobal_Y2026_Req84NsIndexation_nsSchedule26 : CaGlobal.Y2026.Req84NsIndexation.nsSchedule26 .published = TaxKernel.Schedule.ofList [(0, 879), (30995 * 100, 1495), (61991 * 100, 1667), (97417 * 100, 1750), (157124 * 100, 2100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_122nd_20260101.txt (sha256 a0bf6e4647e7bf27, offset 92374), in force: CRA T4127 Payroll Deductions Formulas, 122nd edition (effective 1 January 2026), official CRA publication saved by A4 (an archived copy of canada.ca), text by pdftotext; Table 8.2 2026 Nova Scotia basic personal amount (index 0.016): "NS 11,932 0.016 0.200 2,000". Reviewed. -/
theorem anchor_CaGlobal_Y2026_Req84NsIndexation_nsBpa26 : CaGlobal.Y2026.Req84NsIndexation.nsBpa26 = 11932 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/on_90l06.txt (sha256 f441f32a9d4c3886, offset 18360), in force: Land Transfer Tax Act, R.S.O. 1990, c. L.6, e-Laws consolidation in force from 2026-04-24; s. 2 (1) (a), (b): "one-half of 1 per cent of the value of the consideration for the conveyance up to and including $55,000, (ii) 1 per cent of the value of the consideration that exceeds $55,000 up to and including $250,000, (iii) 1.5 per cent of the value of the consideration that exceeds $250,000 up to and including $400,000, and (iv) 2 per cent of the value of the consideration that exceeds $400,000; and (b) if t". Reviewed. -/
theorem anchor_CaGlobal_Transfers_lttHome : CaGlobal.Transfers.lttHome.sched = TaxKernel.Schedule.ofList [(0, 50), (55000, 100), (250000, 150), (400000, 200), (2000000, 200 + 50)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/on_90l06.txt (sha256 f441f32a9d4c3886, offset 18360), in force: Land Transfer Tax Act, R.S.O. 1990, c. L.6, e-Laws consolidation in force from 2026-04-24; s. 2 (1) (a): "one-half of 1 per cent of the value of the consideration for the conveyance up to and including $55,000, (ii) 1 per cent of the value of the consideration that exceeds $55,000 up to and including $250,000, (iii) 1.5 per cent of the value of the consideration that exceeds $250,000 up to and including $400,000, and (iv) 2 per cent of the value of the consideration that exceeds $400,000;". Reviewed. -/
theorem anchor_CaGlobal_Transfers_lttOther : CaGlobal.Transfers.lttOther.sched = TaxKernel.Schedule.ofList [(0, 50), (55000, 100), (250000, 150), (400000, 200)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/on_90e11.txt (sha256 dbfc6b26fd59db1e, offset 24619), in force: Employer Health Tax Act, R.S.O. 1990, c. E.11, e-Laws consolidation in force from 2025-11-27; s. 2 exemption amount (an eligible employer: total Ontario remuneration up to $5,000,000): "(c) $1,000,000 for a year in the nine-year period consisting of 2020 to 2028". Reviewed. -/
theorem anchor_CaGlobal_Social_eht_a : CaGlobal.Social.eht 2000000 = (2000000 - 1000000) * 195 / 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/on_90e11.txt (sha256 dbfc6b26fd59db1e, offset 17056), in force: Employer Health Tax Act, R.S.O. 1990, c. E.11, e-Laws consolidation in force from 2025-11-27; s. 3 rate 1.95 per cent above $400,000 (the graduated table only reaches payrolls an exemption of $1,000,000 already clears): "1.95 per cent. TABLE Total Ontario Remuneration Rate". Reviewed. -/
theorem anchor_CaGlobal_Social_eht_b : CaGlobal.Social.eht 6000000 = 6000000 * 195 / 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_fulltext_20261211.txt (sha256 d276363266072fdd, offset 6397430), in force: Income Tax Act (R.S.C. 1985, c. 1 (5th Supp.)), Justice Laws full text fetched 2026-12-11; s. 212 (2) dividends: "(2) Every non-resident person shall pay an income tax of 25% on every amount that a corporation resident in Canada pays or credits". Reviewed. -/
theorem anchor_CaGlobal_Corporate_wht_a : (CaGlobal.Corporate.wht.rules.map (·.rateBp)).head? = some (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_fulltext_20261211.txt (sha256 d276363266072fdd, offset 6379730), in force: Income Tax Act (R.S.C. 1985, c. 1 (5th Supp.)), Justice Laws full text fetched 2026-12-11; s. 212 (1) (a), (b), (d): "212 (1) Every non-resident person shall pay an income tax of 25% on every amount that a person resident in Canada pays or credits". Reviewed. -/
theorem anchor_CaGlobal_Corporate_wht_b : (CaGlobal.Corporate.wht.rules.map (·.rateBp)).drop 1 = [25 * 100, 25 * 100, 25 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/eta_s165_20261211.txt (sha256 9523794db14e1845, offset 1160), in force: Excise Tax Act s. 165 (1), Justice Laws section page fetched 2026-12-11 (family carried to 2026: .same): "calculated at the rate of 5% on the value of the consideration for the supply.". Reviewed. -/
theorem anchor_CaGlobal_Consumption_vat_a : CaGlobal.Consumption.vat.standard = 5 * 100 + 8 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/eta_sch8_20261211.txt (sha256 40ffecfa09e86389, offset 1045), in force: Excise Tax Act Schedule VIII, Justice Laws page "Act current to 2026-11-29 and last amended on 2026-10-29": "Participating Province Tax Rate 1 Ontario 8%". Reviewed. -/
theorem anchor_CaGlobal_Consumption_vat_b : CaGlobal.Consumption.vat.standard = 5 * 100 + 8 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/toronto_mc_760.txt (sha256 d4f2fc77b6b20433, offset 30621), in force: Toronto Municipal Code ch. 760 (official PDF, live 2026-11-21), family carried to 2026 by mltt26; § 760-9.2 B (other land): "(1) one-half of 1 percent of the value of the consideration for the conveyance up to and including $55,000; (2) 1 percent of the value of the consideration which exceeds $55,000 up to and including $250,000; (3) 1.5 percent of the value of the consideration which exceeds $250,000 up to and including $400,000; and (4) 2 percent of the value of the consideration which exceeds $400,000.". Reviewed. -/
theorem anchor_CaGlobal_Transfers_mlttOther : CaGlobal.Transfers.mlttOther.sched = TaxKernel.Schedule.ofList [(0, 50), (55000, 100), (250000, 150), (400000, 200)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/eta_s165_20261211.txt (sha256 9523794db14e1845, offset 1006), in force: Excise Tax Act s. 165 (1) (GST 5 %), Justice Laws consolidation fetched 2026-12-11; non-participating provinces only (the HST rates of NB / NL / PE / NS rest on SOR/2010-117, not saved): "165 (1) Subject to this Part, every recipient of a taxable supply made in Canada shall pay to Her Majesty in right of Canada tax in respect of the supply calculated at the rate of 5% on the value of the consideration for the supply". Reviewed. -/
theorem anchor_CaGlobal_provinceGstRate_gst : CaGlobal.Consumption.provinceGstRate "AB" "2026-06-01" = 5 * 1000 ∧ CaGlobal.Consumption.provinceGstRate "QC" "2026-06-01" = 5 * 1000 ∧ CaGlobal.Consumption.provinceGstRate "BC" "2026-01-01" = 5 * 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/toronto_mc_760.txt (sha256 d4f2fc77b6b20433, offset 558), in force: Toronto Municipal Code Chapter 760 (Municipal Land Transfer Tax) § 760-10 as saved 11.12.2026 (in force 2026): "§ 760-10. Minimum tax. § 760-11. Apportionment of consideration. § 760-12. Conveyance after tax deferral and cancellation. § 760-13. Tax to be payable on one registration only. § 760-14. Exemptions. § 760-15. Chief Financial Officer and Treasurer's certification, electronic registration. § 760-16. Chief Financial Officer and Treasurer's certification, other registration. § 760-17. Person liable fo". Reviewed. -/
theorem anchor_CaGlobal_Transfers_mlttMinimum : CaGlobal.Transfers.mlttMinimum 71 = 0 ∧ CaGlobal.Transfers.mlttMinimum 72 = 72 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ca_ita_s120_gl_20261212.md (sha256 5564f025cfd50282, offset 668), in force: Global law canada-law (Justice Laws consolidation): Income Tax Act s. 120 (2): Quebec abatement 3 % of the tax otherwise payable; with FPFAA s. 27 (2)-(3) 8.5 + 5 units (16.5 % in all): "an amount that bears the same relation to 3% of the tax otherwise payable under this Part". Reviewed. -/
theorem anchor_Ca_quebecAbatementRate_ita_a21 : CaGlobal.Y2026.Req03QuebecAbatement.quebecAbatementRate = (3 + 5) * 100 + 85 * 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ca_fpfaa_s27_gl_20261212.md (sha256 f745910d1a7350f5, offset 632), in force: Global law canada-law (Justice Laws consolidation): Federal-Provincial Fiscal Arrangements Act s. 27 (2)-(3): 8.5 and 5 abatement units added to the ITA s. 120 (2) 3 % (16.5 % in all): "(2) There shall be added 8.5 units where, in a province for a fiscal year, the Minister determines the increase under subsection (1) on the basis of the aggregate of - (a) seventy-five per cent of the additional tax abatement applicable in respect of the province for the calendar year ending in the fiscal year, and - (b) twenty-five per cent of the additional tax abatement applicable in respect of". Reviewed. -/
theorem anchor_Ca_quebecAbatementRate_fpfaa_a21 : CaGlobal.Y2026.Req03QuebecAbatement.quebecAbatementRate = 3 * 100 + 85 * 10 + 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ca_on_eata_s2_gl_20261212.md (sha256 0d64f70455ccc1a0, offset 2097), in force: Global law canada-ontario-law (e-Laws, latest version from 2024-05-16): Estate Administration Tax Act, 1998 s. 2 (6.1): $15 for each $1,000 or part thereof above $50,000 (s. 2 (2) (b): none up to $50,000): "(6.1) The amount of tax payable upon the issuance of an estate certificate for which application is made on or after January 1, 2020 is $15 for each $1,000 or part thereof by which the value of the estate exceeds $50,000.". Reviewed. -/
theorem anchor_CaGlobal_Y2Estate22_family26_a21 : ((CaGlobal.Y2Estate22.family26.run [] { id := "g", household := { id := "g" }, transfers := [{ kind := .inheritance, value := 100000, relation := .child }] } []).map (·.due)) = [(100000 - 50000) / 1000 * 15] ∧ ((CaGlobal.Y2Estate22.family26.run [] { id := "g", household := { id := "g" }, transfers := [{ kind := .inheritance, value := 50001, relation := .child }] } []).map (·.due)) = [1 * 15] ∧ ((CaGlobal.Y2Estate22.family26.run [] { id := "g", household := { id := "g" }, transfers := [{ kind := .inheritance, value := 75500, relation := .child }] } []).map (·.due)) = [(75500 - 50000 + 999) / 1000 * 15] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ca_bc_ptta_rsbc1996-c378_bclaws_20261127.txt (sha256 41c7722cecc17d7a, offset 37167), in force: Property Transfer Tax Act [RSBC 1996] c. 378 (BC Laws consolidation current to 24.11.2026; copied by A25 from exchange/law/CA + ARCHIVE_INDEX) s. 3 (1) (a)-(c): 1 % to $200 000, 2 % to $2 000 000, 3 % above (dollars x bp): 200 000, 2 000 000 and 3 000 000: "General rate of tax 3 (1) The tax payable under section 2 in respect of a taxable transaction is the sum of the following: (a) 1% of the taxable transaction's fair market value that does not exceed $200 000; (b) 2% of that fair market value that exceeds $200 000 but does not exceed $2 000 000; (c) 3% of that fair market value that exceeds $2 000 000". Reviewed. -/
theorem anchor_CaGlobal_BcTransfer_generalTicks_a25 : CaGlobal.BcTransfer.generalTicks 200000 = 200000 * 100 ∧ CaGlobal.BcTransfer.generalTicks 2000000 = 200000 * 100 + 1800000 * 200 ∧ CaGlobal.BcTransfer.generalTicks 3000000 = 200000 * 100 + 1800000 * 200 + 1000000 * 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ca_cra_tax_rates_2026_20261127.txt (sha256 427e777d74079ad1, offset 1062), in force: CRA, Tax rates and income brackets, federal rate for 2026 (canada.ca, fetched 27.11.2026; copied by A25 from exchange/law/CA + ARCHIVE_INDEX): the 29 % bracket begins above $181,440, the ITA s. 127.51 C AMT exemption amount for 2026 (cents); the 2025 value 177,882 is not on this page: "Federal rate for 2026 The rate is determined by the Government of Canada. Federal rate: 2026 Each portion of your taxable income from up to is taxed at $0 $58,523 14% $58,523.01 $117,045 20.5% $117,045.01 $181,440 26% $181,440.01 $258,482 29%". Reviewed. -/
theorem anchor_CaGlobal_MinimumTax_exemption_2026_a25 : CaGlobal.MinimumTax.exemption 2026 = 181440 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ca_cra_tax_rates_2026_20261127.txt (sha256 427e777d74079ad1, offset 1461), in force: CRA, Tax rates and income brackets, Alberta rate for 2026 (canada.ca, fetched 27.11.2026; copied by A25 from exchange/law/CA + ARCHIVE_INDEX): 8 % to $61,200, 10 % to $154,259, 12 % to $185,111, 13 % to $246,813, 14 % to $370,220, 15 % above (the 2026 branch; cents): "Alberta Alberta rate: 2026 Each portion of your taxable income from up to is taxed at $0 $61,200 8% $61,200.01 $154,259 10% $154,259.01 $185,111 12% $185,111.01 $246,813 13% $246,813.01 $370,220 14% $370,220.01 unlimited 15%". Reviewed. -/
theorem anchor_CaGlobal_Cover_abSched_2026_a25 : CaGlobal.Cover.abSched 2026 = TaxKernel.Schedule.ofList [(0, 8 * 100), (61200 * 100, 10 * 100), (154259 * 100, 12 * 100), (185111 * 100, 13 * 100), (246813 * 100, 14 * 100), (370220 * 100, 15 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_123rd_20260701.txt (sha256 8e3d4df662c7cbcf, offset 30697), in force: CRA T4127 Payroll Deductions Formulas, 123rd edition, effective 1 July 2026, Table 8.1 Prince Edward Island (A $, V, KP $; from the first payroll in July 2026, 21 % prorated for PEI Income Tax Act s. 7 (f) 20 % above $200,000, 2026 c. 12): the model's rows are listed from the top bracket down, V in 1/10000: "A 0 33,928 65,820 106,890 142,520 200,000 PE V 0.0950 0.1347 0.1660 0.1762 0.1900 0.2100 KP 0 1,347 3,407 4,497 6,464 10,464". Reviewed.Q6. -/
theorem anchor_CaGlobal_Cover_provRowsJul26_PE_mq6 : CaGlobal.Cover.provRowsJul26 "PE" = [(200000, 2100, 10464), (142520, 1900, 6464), (106890, 1762, 4497), (65820, 1660, 3407), (33928, 1347, 1347), (0, 950, 0)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_122nd_20260101.txt (sha256 a0bf6e4647e7bf27, offset 90090), in force: CRA T4127 Rev. 26 (25/11), effective 2026-01-01: EI maximum insurable earnings 2026 (EI Act s. 4): "first $68,900 of insurable earnings". Reviewed. -/
theorem anchor_O7_ei_0 : CaTax26.y2026.eiMie = 68900 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_122nd_20260101.txt (sha256 a0bf6e4647e7bf27, offset 90372), in force: CRA T4127 Rev. 26 (25/11), effective 2026-01-01: EI employee premium rate 2026 outside Quebec, worked example in ch. 8 (EI Act s. 66): "$30,000 × 1.63% = $489.00". Reviewed. -/
theorem anchor_O7_ei_1 : CaTax26.y2026.eiRate = 163 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_122nd_20260101.txt (sha256 a0bf6e4647e7bf27, offset 49114), in force: CRA T4127 Rev. 26 (25/11), effective 2026-01-01: CPP YMPE 2026 (CPP Act s. 18): "($74,600.00 × (PM/12))". Reviewed. -/
theorem anchor_O7_cpp_2 : CaTax26.y2026.cppYmpe = 74600 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_122nd_20260101.txt (sha256 a0bf6e4647e7bf27, offset 94838), in force: CRA T4127 Rev. 26 (25/11), effective 2026-01-01: CPP YAMPE 2026, Table 8.6 row CPP (Canada except QC), YAMPE column (CPP Act s. 18.1): "85,000.00". Reviewed. -/
theorem anchor_O7_cpp_3 : CaTax26.y2026.cppYampe = 85000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_122nd_20260101.txt (sha256 a0bf6e4647e7bf27, offset 92438), in force: CRA T4127 Rev. 26 (25/11), effective 2026-01-01: Ontario basic personal amount 2026, Table 8.2 (Taxation Act 2007 (Ontario) s. 9, indexed): "ON 12,989". Reviewed. -/
theorem anchor_O7_ontario_4 : CaTax26.y2026.onBpa = 12989 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_122nd_20260101.txt (sha256 a0bf6e4647e7bf27, offset 66684), in force: CRA T4127 Rev. 26 (25/11), effective 2026-01-01: Ontario Health Premium first tier cap V2 (Taxation Act 2007 (Ontario) s. 33.1); field holds 300 as in model: "(i) $300; (ii) 0.06 × (A – $20,000)". Reviewed. -/
theorem anchor_O7_ontario_5 : CaTax26.y2026.onReductionBasic = 300 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_122nd_20260101.txt (sha256 a0bf6e4647e7bf27, offset 66483), in force: CRA T4127 Rev. 26 (25/11), effective 2026-01-01: Ontario surtax thresholds 2026, factor V1 (Taxation Act 2007 (Ontario) s. 16); brackets 53,891/107,785 not anchored here: "Where $5,818 < T4 ≤ $7,446". Reviewed. -/
theorem anchor_O7_ontario_6 : CaTax26.y2026.onSurtaxT1 = 5818 * 100 ∧ CaTax26.y2026.onSurtaxT2 = 7446 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_122nd_20260101.txt (sha256 a0bf6e4647e7bf27, offset 90409), in force: CRA T4127 Rev. 26 (25/11), effective 2026-01-01: EI employee rate 2026 in Quebec (reduced for QPIP), worked example ch. 8: "$38,900 × 1.30% = $505.70". Reviewed. -/
theorem anchor_O7_eiQcRate26_7 : CaGlobal.Y2026.Req03QuebecAbatement.eiQcRate26 = 130 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_01_26e_rev2605.txt (sha256 bc906d826c747125, offset 50865), in force: CRA T4127(E) Rev. 26 (26/05) revised edition, effective 2026-01-01: QPIP employee rate 2026, factor K2Q (revised edition; first edition printed 0.00455): "(P × IE × 0.00430, maximum $442.90)". Reviewed. -/
theorem anchor_O7_qpipEmpRate26_8 : CaGlobal.Y2026.Req03QuebecAbatement.qpipEmpRate26 = 43 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_01_26e_rev2605.txt (sha256 bc906d826c747125, offset 95148), in force: CRA T4127(E) Rev. 26 (26/05) revised edition, effective 2026-01-01: QPIP maximum insurable earnings 2026, Table 8.8 (revised edition): "QC 103,000.00". Reviewed. -/
theorem anchor_O7_qpipMie26_9 : CaGlobal.Y2026.Req03QuebecAbatement.qpipMie26 = 103000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_122nd_20260101.txt (sha256 a0bf6e4647e7bf27, offset 105272), in force: CRA T4127 Rev. 26 (25/11), effective 2026-01-01: Table 8.23 (2025) row "NS 11,744 0.031 0.200 2,000", index-rate column; snippet is the cell only because the checker joins space-separated table cells: "0.031". Reviewed. -/
theorem anchor_O7_cpiFactor2025_10 : CaGlobal.Y2026.Req84NsIndexation.cpiFactor2025 = 1000 + 31 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_122nd_20260101.txt (sha256 a0bf6e4647e7bf27, offset 92384), in force: CRA T4127 Rev. 26 (25/11), effective 2026-01-01: Table 8.2 (2026) row "NS 11,932 0.016 0.200 2,000", index-rate column; snippet is the cell only (checker joins space-separated table cells): "0.016". Reviewed. -/
theorem anchor_O7_cpiFactor2026_11 : CaGlobal.Y2026.Req84NsIndexation.cpiFactor2026 = 1000 + 16 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cra_t4127_122nd_20260101.txt (sha256 a0bf6e4647e7bf27, offset 91476), in force: CRA T4127 Rev. 26 (25/11), effective 2026-01-01: Table 8.1 (2026) Nova Scotia rates, first bracket rate (NS Income Tax Act s. 8): "NS V 0.0879". Reviewed. -/
theorem anchor_O7_nsLowRate_12 : CaGlobal.Y2026.Req84NsIndexation.nsLowRate = 879 := by decide
