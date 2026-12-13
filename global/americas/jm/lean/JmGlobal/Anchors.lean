import JmGlobal.Consumption
import JmGlobal.F1Excise2
import JmGlobal.F2Property17
import JmGlobal.G2Wages7
import JmGlobal.Social
import JmGlobal.Y2026.Model
import JmGlobal.Y2026.Pit.Basic

/-!
# JmGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/taj_gct1.txt (sha256 c209b9b2cadaa15c, offset 22840), in force: Tax Administration Jamaica, official GCT page (jamaicatax.gov.jm/general-consumption-tax1, saved 21.11.2026): GCT Act rates as administered in 2026 (rate history: 15 % from April 2020; registration threshold from 1 April 2025): "History of the standard rate: Date Percentage October 1991 10.0% June 1993 12.5% April 1995 15.0% May 2005 16.5% January 2010 17.5% June 2012 16.5% April 2020 15.0%". Reviewed. -/
theorem anchor_JmGlobal_Consumption_vat : JmGlobal.Consumption.vat.standard = 15 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_tariff_eff2025-10-06.txt (sha256 d6ec344a0ce7c3b9, offset 121865), in force: Jamaica Customs Agency, Integrated Tariff based on HS 2022 (effective October 6, 2025; official printable tariff jca.gov.jm, saved via an archived copy 22.1.2026, latest in the record): columns ID 01 (import duty) and ENVL20 (environmental levy 0.005): "1006301100 In packages for retail sale 0.25 - 0.15 - - - - 0.003 0.005". Reviewed. -/
theorem anchor_JmGlobal_Consumption_tariff : (JmGlobal.Consumption.tariff.lines.find? (·.hs == TaxKernel.Global.HsCode.ofText "1006.30")).map (·.adValoremBp) = some (25 * 100 + 50) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_tariff_eff2025-10-06.txt (sha256 d6ec344a0ce7c3b9, offset 197645), in force: Jamaica Customs Agency, Integrated Tariff based on HS 2022 (effective October 6, 2025; official printable tariff jca.gov.jm, saved via an archived copy 22.1.2026, latest in the record): columns SCTA08 special consumption tax J$ 1,230 per LPA (beer), in force to the May 2026 change: "2203001010 alcohol by vol. 0.4 per litre 0.15 - - J$ 1,230 per LPA - 0.003 0.005". Reviewed. -/
theorem anchor_JmGlobal_F1Excise2_rules26 : (JmGlobal.F1Excise2.rules26[0]?).map (·.perUnitNum) = some 1230 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/propertytax_sched1_gl_2017.txt (sha256 52b6c27da7401c63, offset 96), in force: Property Tax Act, First Schedule as substituted by the Property Tax (Amendment) Act 6 of 2017 (lexifina/jamaica-law@1833a42 consolidation, items 1-5; no later amendment held): $1,000 to $400,000, then 0.50 / 0.55 / 0.60 / 0.65 % by slice to $4,500,000; points at each item edge (items 6-9 above $4.5 m are not in this file): "All parishes 1. On property the unimproved value of which is $400,000.00 or less $1,000.00 2. On property the unimproved value ... of which exceeds $400,000.00 but does not exceed$800,000.00 afor the first$400,000.00 ... $1,000.00 b for every dollar thereafter ... 0.50% 3. On property the unimproved value of which exceeds $800,000.00 but does not exceed$1,500,000.00 afor the first$400,000.00 $1,00". Reviewed. -/
theorem anchor_JmGlobal_Y2026_jmPropertyTax : JmGlobal.Y2026.jmPropertyTax 400000 = 1000 ∧ JmGlobal.Y2026.jmPropertyTax 800000 = 1000 + 50 * 400000 / 10000 ∧ JmGlobal.Y2026.jmPropertyTax 1500000 = 1000 + 50 * 400000 / 10000 + 55 * 700000 / 10000 ∧ JmGlobal.Y2026.jmPropertyTax 3000000 = 1000 + 50 * 400000 / 10000 + 55 * 700000 / 10000 + 60 * 1500000 / 10000 ∧ JmGlobal.Y2026.jmPropertyTax 4500000 = 1000 + 50 * 400000 / 10000 + 55 * 700000 / 10000 + 60 * 1500000 / 10000 + 65 * 1500000 / 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/taj_gct1.txt (sha256 c209b9b2cadaa15c, offset 10227), in force: Tax Administration Jamaica, official GCT page (jamaicatax.gov.jm/general-consumption-tax1, saved 21.11.2026): GCT Act rates as administered in 2026 (rate history: 15 % from April 2020; registration threshold from 1 April 2025): "Effective April 1,2025, that value of supply is $15,000,000 over a 12-month period". Reviewed. -/
theorem anchor_JmGlobal_Consumption_vat_threshold : JmGlobal.Consumption.vat.threshold = 15000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/taj_gct1.txt (sha256 c209b9b2cadaa15c, offset 7216), in force: Tax Administration Jamaica, official GCT page (jamaicatax.gov.jm/general-consumption-tax1, saved 21.11.2026): GCT Act rates as administered in 2026 (rate history: 15 % from April 2020; registration threshold from 1 April 2025): "telephone services, telephone instrument and telephone cards which are taxed at twenty five percent (25%); and tourism services which are taxed at ten percent (10%)". Reviewed. -/
theorem anchor_JmGlobal_Consumption_vat_special : JmGlobal.Consumption.vat.reduced2 = 25 * 100 ∧ JmGlobal.Consumption.vat.reduced = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_tariff_eff2025-10-06.txt (sha256 d6ec344a0ce7c3b9, offset 196521), in force: Jamaica Customs Agency, Integrated Tariff based on HS 2022 (effective October 6, 2025; official printable tariff jca.gov.jm, saved via an archived copy 22.1.2026, latest in the record): columns ID 01 (import duty) and ENVL20 (environmental levy 0.005): "2202101000 Aerated waters 0.2 - 0.15 - - - - 0.003 0.005". Reviewed. -/
theorem anchor_JmGlobal_Consumption_tariff_hs220210 : (JmGlobal.Consumption.tariff.lines.find? (·.hs == TaxKernel.Global.HsCode.ofText "2202.10")).map (·.adValoremBp) = some (20 * 100 + 50) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_tariff_eff2025-10-06.txt (sha256 d6ec344a0ce7c3b9, offset 216131), in force: Jamaica Customs Agency, Integrated Tariff based on HS 2022 (effective October 6, 2025; official printable tariff jca.gov.jm, saved via an archived copy 22.1.2026, latest in the record): columns ID 01 (import duty) and ENVL20 (environmental levy 0.005): "2402200000 Cigarettes containing tobacco 0.4 - 0.15 - - $17 per stick - 0.003 0.005". Reviewed. -/
theorem anchor_JmGlobal_Consumption_tariff_hs240220 : (JmGlobal.Consumption.tariff.lines.find? (·.hs == TaxKernel.Global.HsCode.ofText "2402.20")).map (·.adValoremBp) = some (40 * 100 + 50) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_tariff_eff2025-10-06.txt (sha256 d6ec344a0ce7c3b9, offset 496380), in force: Jamaica Customs Agency, Integrated Tariff based on HS 2022 (effective October 6, 2025; official printable tariff jca.gov.jm, saved via an archived copy 22.1.2026, latest in the record): columns ID 01 (import duty) and ENVL20 (environmental levy 0.005): "4901999000 Other 0 - 0.15 - - - - - 0.005". Reviewed. -/
theorem anchor_JmGlobal_Consumption_tariff_hs490199 : (JmGlobal.Consumption.tariff.lines.find? (·.hs == TaxKernel.Global.HsCode.ofText "4901.99")).map (·.adValoremBp) = some (0 * 100 + 50) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_tariff_eff2025-10-06.txt (sha256 d6ec344a0ce7c3b9, offset 576681), in force: Jamaica Customs Agency, Integrated Tariff based on HS 2022 (effective October 6, 2025; official printable tariff jca.gov.jm, saved via an archived copy 22.1.2026, latest in the record): columns ID 01 (import duty) and ENVL20 (environmental levy 0.005): "6109101000 T-shirts 0.2 - 0.15 - - - - 0.003 0.005". Reviewed. -/
theorem anchor_JmGlobal_Consumption_tariff_hs610910 : (JmGlobal.Consumption.tariff.lines.find? (·.hs == TaxKernel.Global.HsCode.ofText "6109.10")).map (·.adValoremBp) = some (20 * 100 + 50) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_tariff_eff2025-10-06.txt (sha256 d6ec344a0ce7c3b9, offset 585862), in force: Jamaica Customs Agency, Integrated Tariff based on HS 2022 (effective October 6, 2025; official printable tariff jca.gov.jm, saved via an archived copy 22.1.2026, latest in the record): columns ID 01 (import duty) and ENVL20 (environmental levy 0.005): "6203421010 Denim trousers 0.2 - 0.15 - - - - 0.003 0.005". Reviewed. -/
theorem anchor_JmGlobal_Consumption_tariff_hs620342 : (JmGlobal.Consumption.tariff.lines.find? (·.hs == TaxKernel.Global.HsCode.ofText "6203.42")).map (·.adValoremBp) = some (20 * 100 + 50) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_tariff_eff2025-10-06.txt (sha256 d6ec344a0ce7c3b9, offset 812513), in force: Jamaica Customs Agency, Integrated Tariff based on HS 2022 (effective October 6, 2025; official printable tariff jca.gov.jm, saved via an archived copy 22.1.2026, latest in the record): columns ID 01 (import duty) and ENVL20 (environmental levy 0.005): "8471300000 unit, a keyboard and a display 0 - 0.15 - - - - - 0.005". Reviewed. -/
theorem anchor_JmGlobal_Consumption_tariff_hs847130 : (JmGlobal.Consumption.tariff.lines.find? (·.hs == TaxKernel.Global.HsCode.ofText "8471.30")).map (·.adValoremBp) = some (0 * 100 + 50) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_tariff_eff2025-10-06.txt (sha256 d6ec344a0ce7c3b9, offset 844301), in force: Jamaica Customs Agency, Integrated Tariff based on HS 2022 (effective October 6, 2025; official printable tariff jca.gov.jm, saved via an archived copy 22.1.2026, latest in the record): columns ID 01 (import duty) and ENVL20 (environmental levy 0.005): "8517130000 Smartphones 0.2 - 0.25 - - - - 0.003 0.005". Reviewed. -/
theorem anchor_JmGlobal_Consumption_tariff_hs851713 : (JmGlobal.Consumption.tariff.lines.find? (·.hs == TaxKernel.Global.HsCode.ofText "8517.13")).map (·.adValoremBp) = some (20 * 100 + 50) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_tariff_eff2025-10-06.txt (sha256 d6ec344a0ce7c3b9, offset 856542), in force: Jamaica Customs Agency, Integrated Tariff based on HS 2022 (effective October 6, 2025; official printable tariff jca.gov.jm, saved via an archived copy 22.1.2026, latest in the record): columns ID 01 (import duty) and ENVL20 (environmental levy 0.005): "8528720010 32 inches. 0.2 - 0.15 - - - - 0.003 0.005". Reviewed. -/
theorem anchor_JmGlobal_Consumption_tariff_hs852872 : (JmGlobal.Consumption.tariff.lines.find? (·.hs == TaxKernel.Global.HsCode.ofText "8528.72")).map (·.adValoremBp) = some (20 * 100 + 50) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_tariff_eff2025-10-06.txt (sha256 d6ec344a0ce7c3b9, offset 198871), in force: Jamaica Customs Agency, Integrated Tariff based on HS 2022 (effective October 6, 2025; official printable tariff jca.gov.jm, saved via an archived copy 22.1.2026, latest in the record): columns SCTA08 J$ 1,230 per LPA (wine), in force to the May 2026 change: "2204210010 hotels/resort cottages 0.4 litre 0.15 - - J$ 1,230 per LPA - 0.003 0.005". Reviewed. -/
theorem anchor_JmGlobal_F1Excise2_rules26_wine : (JmGlobal.F1Excise2.rules26[2]?).map (·.perUnitNum) = some 1230 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_tariff_eff2025-10-06.txt (sha256 d6ec344a0ce7c3b9, offset 203019), in force: Jamaica Customs Agency, Integrated Tariff based on HS 2022 (effective October 6, 2025; official printable tariff jca.gov.jm, saved via an archived copy 22.1.2026, latest in the record): columns SCTA08 J$ 1,230 per LPA (brandy / spirits), in force to the May 2026 change: "2208201010 resorts 0.4 0.35 0.15 - - J$ 1,230 per LPA - 0.003 0.005". Reviewed. -/
theorem anchor_JmGlobal_F1Excise2_rules26_spirits : (JmGlobal.F1Excise2.rules26[4]?).map (·.perUnitNum) = some 1230 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_tariff_eff2025-10-06.txt (sha256 d6ec344a0ce7c3b9, offset 216131), in force: Jamaica Customs Agency, Integrated Tariff based on HS 2022 (effective October 6, 2025; official printable tariff jca.gov.jm, saved via an archived copy 22.1.2026, latest in the record): columns SCTA08 $17 per stick (cigarettes), in force to the May 2026 change: "2402200000 Cigarettes containing tobacco 0.4 - 0.15 - - $17 per stick - 0.003 0.005". Reviewed. -/
theorem anchor_JmGlobal_F1Excise2_rules26_cig : (JmGlobal.F1Excise2.rules26[6]?).map (·.perUnitNum) = some 17 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_taj_iitt_rates_2013-2028_upd202504_20261127.txt (sha256 91b9da971fd5b97b, offset 64), in force: TAJ, Individual income tax rates, threshold and exemptions 2013-2028 (jamaicatax.gov.jm, last updated April 2025, fetched 27.11.2026; copied by A25 from exchange/law/JM + ARCHIVE_INDEX), column 2026**: IITT 1,876,614: "YEARS OF ASSESSMENT 2013/14 2015 2016** 2017** 2018- 2024** 2025** 2026** 2027** 2028** 2023** RATES OF INCOME TAX 25% 25% 25% & 25% & 25% & 25% & 25% & 25% & 25% & 25% & 30% 30% 30% 30% 30% 30% 30% 30% INDIVIDUAL INCOME TAX THRESHOLD 507,312 557,232 796,536 1,375,140 1,500,096 1,650,090 1,774,554 1,876,614 1,978,212 2,003". Reviewed. -/
theorem anchor_JmTax26_threshold_a25 : JmTax26.threshold = 1876614 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_taj_iitt_rates_2013-2028_upd202504_20261127.txt (sha256 91b9da971fd5b97b, offset 400), in force: TAJ, Individual income tax rates, threshold and exemptions 2013-2028 (jamaicatax.gov.jm, last updated April 2025, fetched 27.11.2026; copied by A25 from exchange/law/JM + ARCHIVE_INDEX), column 2026**: age relief 250,040: "TOTAL RELIEF FOR PENSIONERS AS WELL AS PERSONS 65 YEARS AND OVER IITT 507,312 557,232 796,536 1,375,140 1,500,096 1,650,090 1,774,554 1,876,614 1,978,212 2,003,496 AGE RELIEF 80,000 80,000 80,000 80,000 80,000 207,530 250,040 250,040 250,040 250,040 TOTAL RELIEF FOR INDIVIDUALS 65YRS 587,312 637,232 876,616 1,455,140 1,580,096 1,857,620 2,024,594 2,126,654 2,228,252 2,253,536 AND OVER (NON-PENSION". Reviewed. -/
theorem anchor_JmTax26_ageRelief_a25 : JmTax26.ageRelief = 250040 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_taj_iitt_rates_2013-2028_upd202504_20261127.txt (sha256 91b9da971fd5b97b, offset 400), in force: TAJ, Individual income tax rates, threshold and exemptions 2013-2028 (jamaicatax.gov.jm, last updated April 2025, fetched 27.11.2026; copied by A25 from exchange/law/JM + ARCHIVE_INDEX), column 2026**: pension relief 250,040: "TOTAL RELIEF FOR PENSIONERS AS WELL AS PERSONS 65 YEARS AND OVER IITT 507,312 557,232 796,536 1,375,140 1,500,096 1,650,090 1,774,554 1,876,614 1,978,212 2,003,496 AGE RELIEF 80,000 80,000 80,000 80,000 80,000 207,530 250,040 250,040 250,040 250,040 TOTAL RELIEF FOR INDIVIDUALS 65YRS 587,312 637,232 876,616 1,455,140 1,580,096 1,857,620 2,024,594 2,126,654 2,228,252 2,253,536 AND OVER (NON-PENSION". Reviewed. -/
theorem anchor_JmTax26_pensionRelief_a25 : JmTax26.pensionRelief = 250040 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_taj_iitt_rates_2013-2028_upd202504_20261127.txt (sha256 91b9da971fd5b97b, offset 1539), in force: TAJ, Individual income tax rates, threshold and exemptions 2013-2028 (jamaicatax.gov.jm, last updated April 2025, fetched 27.11.2026; copied by A25 from exchange/law/JM + ARCHIVE_INDEX), column 2026**, note: statutory income above the threshold up to $6M at 25 %, in excess of $6M a year at 30 %: "NOTE: ** For years of assessment 2016 Period July to December and January to Decemebr for subsequent years, Statutory Income (SI) above the Threshold up to $6M is taxed at 25%. SI in excess of $6M July to December 2016 or $1M monlty and $6M yearly or $500,000 monthly for years subsequent to 2016 is taxed at 30%.". Reviewed. -/
theorem anchor_JmTax26_sched_a25 : JmTax26.sched = TaxKernel.Schedule.ofList [(0, 0), (1876614, 25 * 100), (6000000, 30 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_taj_iitt_rates_2013-2028_upd202504_20261127.txt (sha256 91b9da971fd5b97b, offset 1539), in force: TAJ, Individual income tax rates, threshold and exemptions 2013-2028 (jamaicatax.gov.jm, last updated April 2025, fetched 27.11.2026; copied by A25 from exchange/law/JM + ARCHIVE_INDEX), column 2026**, note: 25 % from the threshold to $6M, 30 % above (statutory income 7,000,000, no other relief): "NOTE: ** For years of assessment 2016 Period July to December and January to Decemebr for subsequent years, Statutory Income (SI) above the Threshold up to $6M is taxed at 25%. SI in excess of $6M July to December 2016 or $1M monlty and $6M yearly or $500,000 monthly for years subsequent to 2016 is taxed at 30%.". Reviewed. -/
theorem anchor_JmTax26_taxOf_a25 : JmTax26.taxOf 7000000 JmTax26.threshold = (6000000 - 1876614) * 25 / 100 + (7000000 - 6000000) * 30 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_taj_payroll_rates_employer_dec2025.txt (sha256 6c02b8b96f938e9b, offset 2711), in force: Tax Administration Jamaica, Payroll Taxes and Statutory Contributions (Employee/Employer), PDF of 5 Dec 2025 (jamaicatax.gov.jm payroll publications): employer rates as administered for 2025 onward; taken as in force 2026 (no later TAJ table found): "NIS Contribution 3% 3% Gross Emoluments not exceeding $5,000,000". Reviewed. -/
theorem anchor_JmGlobal_Social_nis_o7 : JmGlobal.Social.nis.sched = TaxKernel.Schedule.flat (3 * 100) ∧ JmGlobal.Social.nis.ceiling = 5000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_taj_payroll_rates_employer_dec2025.txt (sha256 6c02b8b96f938e9b, offset 2903), in force: Tax Administration Jamaica, Payroll Taxes and Statutory Contributions (Employee/Employer), PDF of 5 Dec 2025 (jamaicatax.gov.jm payroll publications): employer rates as administered for 2025 onward; taken as in force 2026 (no later TAJ table found): "NHT Contribution 2% 3% Gross Emoluments". Reviewed. -/
theorem anchor_JmGlobal_Social_nht_o7 : JmGlobal.Social.nht.sched = TaxKernel.Schedule.flat (3 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_taj_payroll_rates_employer_dec2025.txt (sha256 6c02b8b96f938e9b, offset 2996), in force: Tax Administration Jamaica, Payroll Taxes and Statutory Contributions (Employee/Employer), PDF of 5 Dec 2025 (jamaicatax.gov.jm payroll publications): employer rates as administered for 2025 onward; taken as in force 2026 (no later TAJ table found): "Education Tax 2.25% 3.5% Statutory Income". Reviewed. -/
theorem anchor_JmGlobal_Social_edTax_o7 : JmGlobal.Social.edTax.rateBp = 35 * 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_taj_payroll_rates_employer_dec2025.txt (sha256 6c02b8b96f938e9b, offset 0), in force: Tax Administration Jamaica, Payroll Taxes and Statutory Contributions (Employee/Employer), PDF of 5 Dec 2025 (jamaicatax.gov.jm payroll publications): employer rates as administered for 2025 onward; taken as in force 2026 (no later TAJ table found): "HEART Not applicable 3% employer’s payroll costs exceeds $173,328 per annum". Reviewed. -/
theorem anchor_JmGlobal_Social_heart_o7 : JmGlobal.Social.heart.rateBp = 3 * 100 ∧ JmGlobal.Social.heart.threshold = 173328 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/taj_rates_fees.txt (sha256 948a29c9447cfe90, offset 593), in force: Tax Administration Jamaica, Rates and Fees page (jamaicatax.gov.jm/rates-and-fees, saved copy in law/): Transfer Tax 2 % as administered; taken as in force 2026 (model rate 1/50 = 2 %): "Transfer Tax 2% of market value". Reviewed. -/
theorem anchor_JmGlobal_F2Property17_transfers26_o7 : (JmGlobal.F2Property17.transfers26[0]?).map (fun t => t.rate.bands.map (fun b => b.rateNum * 100 / t.rate.rateDen)) = some [2] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/jm_taj_payroll_rates_employer_dec2025.txt (sha256 6c02b8b96f938e9b, offset 0), in force: Tax Administration Jamaica, Payroll Taxes and Statutory Contributions (Employee/Employer), PDF of 5 Dec 2025: NIS employee 3 % on gross emoluments not exceeding $5,000,000, as administered 2025 onward; taken as in force 2026 (no later TAJ table found): "NIS Contribution 3% 3% Gross Emoluments not exceeding $5,000,000". Reviewed. -/
theorem anchor_JmTax26_nisCeiling_o9 : JmTax26.nisCeiling = 5000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/propertytax_act6_2017_items6-9.txt (sha256 08f73d98696e7267, offset 0), in force: Property Tax Act First Schedule as substituted by the Property Tax (Amendment) Act 2017 (No. 6), item 9 (law-text mirror jamaica-law blob 1833a423); no later amendment found, taken as in force 2026: "(a) - for the first $400,000.00 $1,000.00". Reviewed. -/
theorem anchor_JmGlobal_Y2026_jmPropertyFirstBand_o9 : JmGlobal.Y2026.jmPropertyFirstBand = 400000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mlss_nis_20261213.txt (sha256 6fc53c0cc2f37708, offset 0), in force: Ministry of Labour and Social Security, National Insurance Scheme page (mlss.gov.jm/departments/national-insurance-scheme, saved 13.12.2026): phased-increase table, insurable wage ceiling J$5 million per annum from April 2022 (self-employed rate 6 % from April 2020); no later change published, taken as in force 2026 (model cap 5,000,000 on the self-employed NIS rule): "Insurance Wage Ceiling Per Annum $1.5 Million $1.5 Million (no change) $1.5 Million (no change) April: $3 Million April: $5 Million". Reviewed. -/
theorem anchor_JmGlobal_G2Wages7_levies26_niscap_o9 : (JmGlobal.G2Wages7.levies26[0]?).map (fun l => l.rules.map (·.cap)) = some [5000000] := by decide
