import BzGlobal.Consumption
import BzGlobal.Corporate
import BzGlobal.Property
import BzGlobal.Social

/-!
# BzGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gst_act_cap63_rev2020.txt (sha256 c96734b15f42238e, offset 32807), in force: General Sales Tax Act Cap. 63 Rev. Ed. 2020 s. 9(1)(b); GST (Amendment) Act 34 of 2024 checked in the law mirror: rate not changed; in force 2026: "(b) in any other case, 12.5%". Reviewed.B. -/
theorem anchor_BzGlobal_Consumption_vat_o7b : BzGlobal.Consumption.vat.standard = 1250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_cap48_schedule-ii3.md (sha256 d1d4dd31ddc80710, offset 1126), in force: Customs and Excise Duties Act Cap. 48 s. 21 Schedule II (Rev. Ed. 2020, law mirror); amending Acts 48/2021, 1/2023, 38/2023 (Sched I only; its 22.04 line is grape must), 10/2024, 23/2024, 14/2025, 6/2026 checked: these Sched II lines unchanged; in force 2026. Imperial gallon 4.54609 l, model num/den per litre: "$7.62/Imp. 2203.00.10 00 Beer made from malt 7 Gal. $7.62/Imp. 2203.00.20 00 Stout 8 Gal. Wine of fresh grapes, including fortified wines; 22.04 grape must other than that of heading 20.09 2204.10.00 00 Sparkling wine $20.00/Imp. 9 Gal. In containers holding 2 litres 2204.21.00 00 $20.00/Imp. 10 or less Gal. 2204.29.90 00 Other $20.00/Imp. 11 Gal. Vermouth and other wine of fresh grapes flavoured ". Reviewed.B. -/
theorem anchor_BzGlobal_Consumption_lines_o7b : BzGlobal.Consumption.lines.map (fun l => (l.num, l.den)) = [(762000, 454609), (2000000, 454609), (9000000, 454609), (65, 1000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bz_cap55_2020_adj4.txt (sha256 58816b1ef33dcdfd, offset 147853), in force: Income and Business Tax Act Cap. 55 Rev. Ed. 2020 s. 113(2) (dividend at the Sched. IX rate, (h) 15%), (3) 25%, (4) 15%; not amended by Act 40/2024; in force 2026. Royalty entry (0) not anchored here: s.113 does not list royalties, Sched. IX (h) 15% applies to receipts under s.111(3)/113(2): "(2) Every company which pays dividend shall before making such payment deduct therefrom tax at the rate specified in Schedule IX and shall within seven days render an account and remit the amount so deducted to the Commissioner and every such amount shall be a debt owing from the company to the Government and shall be recoverable as such. 7 of 1999. (3) Every person who pays any management fees, r". Reviewed.B. -/
theorem anchor_BzGlobal_Corporate_wht_o7b : (BzGlobal.Corporate.wht.rules.map (·.rateBp)).take 3 = [1500, 1500, 2500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_sub230_8_2.md (sha256 04ac7615c7e0bf05, offset 1359), in force: Motor Vehicles and Road Traffic (Fees and Duties) Order para. 2 (Sub. Leg. R.E. 2020, law mirror); later MV&RT (Amendment) Regulations S.I. 22/2024, 100/2024, 48/2026 amend the Regulations, not this Order; in force 2026; (a)-(d) 135/200/275/325 by tare 3,000/5,000/10,000 lbs: "(xix) Motor Vehicles other than those specified in paragraphs (i) to (xvii) (a) not exceeding 3,000 lbs. tare 135.00". Reviewed.B. -/
theorem anchor_BzGlobal_Property_bzLicence_o7b : BzGlobal.Property.bzLicence.parts.map (fun p => [p.2.amount 1360, p.2.amount 1361, p.2.amount 2267, p.2.amount 2268, p.2.amount 4535, p.2.amount 4536]) = [[135, 200, 200, 275, 275, 325]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_sub230_8_2.md (sha256 04ac7615c7e0bf05, offset 135), in force: Motor Vehicles and Road Traffic (Fees and Duties) Order para. 2 (Sub. Leg. R.E. 2020, law mirror); later MV&RT (Amendment) Regulations S.I. 22/2024, 100/2024, 48/2026 amend the Regulations, not this Order; in force 2026: "(i) Motor Cycles and Tricycles 75.00". Reviewed.B. -/
theorem anchor_BzGlobal_Property_bzLicenceMc_o7b : BzGlobal.Property.bzLicenceMc.fixed = 75 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_sub44_2_schedule.md (sha256 60d8f99488c4fa8b, offset 1436), in force: Social Security (Contributions) Regulations Schedule Table 2 (S.I. 184 of 2020), "for the period January 6, 2020 until the declaration of the period of Table 3" (no declaration found in the mirror); in force 2026. Model keys rows by actual weekly earnings lower bound (70, 110, 140 ...) (employer column): "$55.00 $4.02 $0.93 $4.95 7.31% $90.00 $6.58 $1.52 $8.10 7.31% $130.00 $9.51 $2.19 $11.70 7.31% $160.00 $10.86 $3.54 $14.40 6.79% $200.00 $12.66 $5.34 $18.00 6.33% $240.00 $14.46 $7.14 $21.60 6.02% $280.00 $16.26 $8.94 $25.20 5.81% $320.00 $18.06 $10.74 $28.80 5.64% $360.00 $19.81 $12.59 $32.40 5.50% $400.00 $21.46 $14.54 $36.00 5.37% $440.00 $23.00 $16.60 $39.60 5.23% $480.00 $24.42 $18.78". Reviewed.B. -/
theorem anchor_BzGlobal_Social_empTable2_o7b : BzGlobal.Social.empTable2.map (·.2) = [402, 658, 951, 1086, 1266, 1446, 1626, 1806, 1981, 2146, 2300, 2442] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_sub44_2_schedule.md (sha256 60d8f99488c4fa8b, offset 2128), in force: Social Security (Collection of Contributions) Regulations Schedule Table 3 "for the period declared by the Minister", in force from 4 Apr 2022 per the Social Security Board (law/ssb_2019_contribution_reform_2026-12-13.txt: "Apr. 4, 2022 – Onwards ... 10% ... $520/wk"); in force 2026. Model keys rows by actual weekly earnings lower bound (70, 110, 140 ... 500) (employer column): "$55.00 $4.47 $1.03 $5.50 8.13% $90.00 $7.31 $1.69 $9.00 8.13% $130.00 $10.56 $2.44 $13.00 8.13% $160.00 $12.06 $3.94 $16.00 7.54% $200.00 $14.06 $5.94 $20.00 7.03% $240.00 $16.06 $7.94 $24.00 6.69% $280.00 $18.06 $9.94 $28.00 6.45% $320.00 $20.06 $11.94 $32.00 6.27% $360.00 $22.02 $13.98 $36.00 6.12% $400.00 $23.85 $16.15 $40.00 5.96% $440.00 $25.55 $18.45 $44.00 5.81% $480.00 $27.14 $20.86 $48.00". Reviewed.B. -/
theorem anchor_BzGlobal_Social_empTable3_o7b : BzGlobal.Social.empTable3.map (·.2) = [447, 731, 1056, 1206, 1406, 1606, 1806, 2006, 2202, 2385, 2555, 2714, 2860] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_sub44_12_2.md (sha256 6dc0fa715ac7a074, offset 641), in force: Social Security Order for persons aged 65 and over, para 2(b)-(c) (Sub. Leg. Cap. 44, 129 of 2000); confirmed in force by the SSB Contributions page (law/ssb_contributions_2026-12-13.txt); in force 2026; $2.60 = 260 cents: "(b) the rate of contribution shall be $2.60 per week or part of a week; (c) the contribution shall be payable by the employer only". Reviewed.B. -/
theorem anchor_BzGlobal_Social_emp65Week_o7b : BzGlobal.Social.emp65Week = 260 := by decide
