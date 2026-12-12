import CaGlobal.Consumption
import CaGlobal.Corporate
import CaGlobal.Social
import CaGlobal.Transfers
import CaGlobal.Y2026.Pit.Params
import CaGlobal.Y2026.Req03QuebecAbatement
import CaGlobal.Y2026.Req84NsIndexation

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
