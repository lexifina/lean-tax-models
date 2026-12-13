import DmGlobal.Consumption
import DmGlobal.Corporate
import DmGlobal.F2Property16
import DmGlobal.Pit
import DmGlobal.Social
import DmGlobal.Y2026.Req31CbcPenalty
import DmGlobal.Y2026.Social

/-!
# DmGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dss_ee_er_rate_table_2012-2031_2024-12.txt (sha256 1d9b2d7cd2451093, offset 1117), in force: Dominica Social Security, Appendix A Table of contribution rates (December 2024 edition): from January 2026 employer 8.00 % (employee 6.75 %); the insurable-earnings ceiling 7,000 a month is not in this table and is not anchored: "From January 2026 6.75% 8.00% 14.75%". Reviewed. -/
theorem anchor_DmGlobal_Y2026_Social_ss26 : DmGlobal.Y2026.Social.ss26.sched = TaxKernel.Schedule.flat (8 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/income_tax_cbc_reporting_act_4_2025.txt (sha256 cf63036269330f1d, offset 20624), in force: Income Tax (Country-by-Country Reporting) Act, Act 4 of 2025, s. 17 (2): EC$5,000 for each day: "the enterprise is liable to a further pecuniary penalty of five thousand dollars for each day or part thereof for". Reviewed. -/
theorem anchor_DmGlobal_Y2026_Req31CbcPenalty_dailyPenaltyXcd : DmGlobal.Y2026.Req31CbcPenalty.dailyPenaltyXcd = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/income_tax_cbc_reporting_act_4_2025.txt (sha256 cf63036269330f1d, offset 3922), in force: Income Tax (Country-by-Country Reporting) Act, Act 4 of 2025, s. 2 (1): less than USD 850 million: "“Excluded MNE Group” means, with respect to any fiscal year of a Group, a Group which has a total consolidated group revenue of less than eight hundred and fifty million United". Reviewed. -/
theorem anchor_DmGlobal_Y2026_Req31CbcPenalty_mneThresholdUsd : DmGlobal.Y2026.Req31CbcPenalty.mneThresholdUsd = 850000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat_act7-2005.txt (sha256 6ef1c86415decec0, offset 33264), in force: VAT Act No. 7 of 2005 s. 9(1)(a) 15 %, (c) 10 % hotel accommodation (to the extent provided in regulations). Amendments 2006/2008/2014/2015 held in law/ do not change s.9(1)(a)/(c) rates as checked; carried to 2026. Conditions: modelled = standard and reduced rates; zero/exempt classes in classOf not pinned here.: "(a) except as provided in subsection (1)(c), 15 per- cent of the value of every taxable supply". Reviewed. -/
-- provenance: statute (VAT Act 7/2005 s. 9(1)(a) 15 %, (c) 10 %)
theorem anchor_DmGlobal_Consumption_vat_o6 : DmGlobal.Consumption.vat.standard = 15 * 100 ∧ DmGlobal.Consumption.vat.reduced = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_amd_act7_2014_s7.md (sha256 14fa009ae123a42b, offset 219), in force: Income Tax (Amendment) Act 7 of 2014 s.7 (company rate), from 1.1.2016 25 %; in force for 2026 (Act of 2026 change to flat 10 % applies from 1.1.2027 to individuals only, not checked for companies). Conditions: modelled = flat company rate; not modelled = incentive regimes.: "(b) from the 1st day of January, 2016 -------- 25%.". Reviewed. -/
-- provenance: statute (ITA (Amd) Act 7/2014 s. 7: 25 % from 1.1.2016)
theorem anchor_DmGlobal_Corporate_regime_o6 : DmGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat (25 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_amd_act15_2007.txt (sha256 54dd5d34fe208e94, offset 1030), in force: Income Tax (Amendment) Act 15 of 2007 s.5 (Third Schedule para 3 substituted): non-resident payments 15 % final; in force 2026 (no later amendment of the rate found in held texts). Conditions: modelled = 15 % on dividend, interest, royalty, services; not modelled = treaty reductions.: "at the rate of fifteen per cent of every dollar of such payment and shall be the final liability". Reviewed. -/
-- provenance: statute (ITA (Amd) Act 15/2007 s. 5: 15 % of every dollar, final)
theorem anchor_DmGlobal_Corporate_wht_o6 : DmGlobal.Corporate.wht.rules.map (·.rateBp) = [15 * 100, 15 * 100, 15 * 100, 15 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/stamp_amd_act5_2023_s3.md (sha256 9631f179a11f2113, offset 266), in force: Stamp (Amendment) Act 5 of 2023 s.3, in force 1.11.2022 (s.1); in force 2026. Conditions: modelled = 2.5 % transferor + 2 % transferee on value; not modelled = exemptions and valuation rules.: "A stamp duty of 4.5% on the value of the real property transferred shall be paid of which 2.5% shall be paid by the transferor and 2% by the transferee". Reviewed. -/
-- provenance: statute (Stamp (Amd) Act 5/2023 s. 3: 2.5 % transferor, 2 % transferee)
theorem anchor_DmGlobal_F2Property16_transfers26_o6 : DmGlobal.F2Property16.transfers26.map (fun t => (t.rate.bands.map (·.rateNum), t.rate.rateDen)) = [([1], 40), ([1], 50)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ss_coll_amend_sro22_2019.txt (sha256 67a866f158bc1e93, offset 925), in force: S.R.O. 22 of 2019 reg. 3 (b) amending reg. 2 (insurable earnings (ii)) of S.R.O. 5 of 1976; made 11.6.2019, no later amendment found; in force for 2026: "in paragraph (ii) by deleting the figure “$6000” and substituting the figure “$7000;”" -- text 7000 x 1 = 7000. Reviewed. -/
theorem anchor_DmGlobal_ssInsurableMonth : DmGlobal.ssInsurableMonth = 7000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dss_pmt_contrib_ee_20261213.txt (sha256 3f0f60d727bd77d6, offset 1240), in force: DSS Employees Payment of Contributions page fetched 13.12.2026 (current); agrees with the DSS rate table Dec 2024: 'From January 2026 6.75%': "every employee in Dominica must contribute an amount of 6.75% of his gross income" -- text 6.75 x 100 = 675. Reviewed. -/
theorem anchor_DmGlobal_ssEmployeeRate : DmGlobal.ssEmployeeRate = 675 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dss_pmt_contrib_se_20261213.txt (sha256 6e379d1bae22cbed, offset 1859), in force: DSS Self-employed Payment of Contributions page, fetched 13.12.2026 (current): "subject to a maximum income of $84,000.00" -- text 84000 x 1 = 84000. Reviewed. -/
theorem anchor_DmGlobal_Social_selfCeiling : DmGlobal.Social.selfCeiling = 84000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dss_home_20261213.txt (sha256 acc9d1bbb83cb306, offset 2612), in force: DSS home page, fetched 13.12.2026 (current): "If you are between the ages of 16 and 65, gainfully employed, and you are your own boss you are Self-Employed" -- text 16 x 1 = 16. Reviewed. -/
theorem anchor_DmGlobal_Social_selfAgeFrom : DmGlobal.Social.selfAgeFrom = 16 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dss_home_20261213.txt (sha256 acc9d1bbb83cb306, offset 2612), in force: DSS home page, fetched 13.12.2026 (current): "If you are between the ages of 16 and 65, gainfully employed, and you are your own boss you are Self-Employed" -- text 65 x 1 = 65. Reviewed. -/
theorem anchor_DmGlobal_Social_selfAgeTo : DmGlobal.Social.selfAgeTo = 65 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dss_pmt_contrib_se_20261213.txt (sha256 6e379d1bae22cbed, offset 1806), in force: DSS Self-employed Payment of Contributions page, fetched 13.12.2026: rate from 1.1.2026: "13.75% of their total income for the preceding year" -- text 13.75 x 100 = 1375. Reviewed. -/
theorem anchor_DmGlobal_Y2026_Social_selfRate26 : DmGlobal.Y2026.Social.selfRate26 = 1375 := by decide
