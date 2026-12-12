import UkGlobal.Consumption
import UkGlobal.Cover2
import UkGlobal.Property
import UkGlobal.Social
import UkGlobal.Y2026.Consumption
import UkGlobal.Y2026.Pit.Household
import UkGlobal.Y2026.Pit.Params
import UkGlobal.Y2026.Pit.Person

/-!
# UkGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2026_s2_20261211.txt (sha256 1147e04232e169af, offset 2725), in force: Finance Act 2026 (c. 11) s. 2, tax year 2026-27 (legislation.gov.uk, enacted text): "For the tax year 2026-27 the main rates of income tax are as follows— (a) the basic rate is 20%, (b) the higher rate is 40%, and (c) the additional rate is 45%.". Reviewed. -/
theorem anchor_UkTax26_p2026_mainRates : UkTax26.p2026.basicRate = 20 * 100 ∧ UkTax26.p2026.higherRate = 40 * 100 ∧ UkTax26.p2026.additionalRate = 45 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2026_s3_20261211.txt (sha256 6dee2fad7c4e11b5, offset 2932), in force: Finance Act 2026 (c. 11) s. 3 (2), tax year 2026-27: "(2) For the tax year 2026-27 the savings rates of income tax are as follows— (a) the savings basic rate is 20%, (b) the savings higher rate is 40%, and (c) the". Reviewed. -/
theorem anchor_UkTax26_p2026_savingsRates : UkTax26.p2026.savingsBasicRate = 20 * 100 ∧ UkTax26.p2026.savingsHigherRate = 40 * 100 ∧ UkTax26.p2026.savingsAdditionalRate = 45 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2026_s4_20261211.txt (sha256 9d5bc9e4e5589269, offset 2729), in force: Finance Act 2026 (c. 11) s. 4 amending ITA 2007 s. 8 (1), (2), from 2026-27; additional rate 39.35 % unchanged: "In section 8 of ITA 2007 (which provides, among other things, for the dividend ordinary rate and dividend upper rate)— (a) in subsection (1) (the dividend ordinary rate), for “8.75%” substitute “10.75%” , and (b) in subsection (2) (the dividend upper rate), for “33.75%” substitute “35.75%”". Reviewed. -/
theorem anchor_UkTax26_p2026_dividendRates : UkTax26.p2026.dividendOrdinaryRate = 1075 ∧ UkTax26.p2026.dividendUpperRate = 3575 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_s35_20261211.txt (sha256 d880e2740f860329, offset 3863), in force: ITA 2007 s. 35 (1), latest version on legislation.gov.uk (fetched 2026-12-11; amount frozen): "An individual who makes a claim is entitled to a personal allowance of [ F3 £12,570 ]". Reviewed. -/
theorem anchor_UkTax26_p2026_personalAllowance : UkTax26.p2026.personalAllowance = 12570 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_s10_20261211.txt (sha256 7e746a8d0a96f0c5, offset 5724), in force: ITA 2007 s. 10 (5), latest version (fetched 2026-12-11): "(5) The basic rate limit is [ F16 £37,700 ]". Reviewed. -/
theorem anchor_UkTax26_p2026_basicRateLimit : UkTax26.p2026.basicRateLimit = 37700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sscba1992_s8_20261211.txt (sha256 4707f9ee1578b030, offset 10166), in force: SSCBA 1992 s. 8 (2), latest version (fetched 2026-12-11): "(2) For the purposes of this Act— (a) the main primary percentage is [ F2 8%; ] and (b) the additional primary percentage is [ F3 2 ] per cent". Reviewed. -/
theorem anchor_UkTax26_p2026_niRates : UkTax26.p2026.niMainRate = 8 * 100 ∧ UkTax26.p2026.niAdditionalRate = 2 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vata_s2_20261211.txt (sha256 f9f7a2b208989b82, offset 4300), in force: VATA 1994 s. 2 (1), latest version (fetched 2026-12-11): "at the rate of [ F3 20 per cent ]". Reviewed. -/
theorem anchor_UkGlobal_Consumption_vat : UkGlobal.Consumption.vat.standard = 20 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sfwfp2025_reg3_20261211.txt (sha256 adaa1def84a416d0, offset 3489), in force: Social Fund Winter Fuel Payment Regulations 2025 (SI 2025/969) reg. 3, legislation.gov.uk current text, for 2026-27 (no relevant benefit, not in residential care): "where P has not reached the age of 80 in or before the qualifying week, the amount of a winter fuel payment is £200. (2) Where P has not reached the age of 80 in or before the qualifying week, the amount of a winter fuel payment is £100 where— (a)a relevant benefit has not been, nor falls to be, paid to P in respect of the qualifying week, and (b)P is— (i)in that week, living with a person entitle". Reviewed. -/
theorem anchor_UkTax26_winterFuelPayment : UkTax26.winterFuelPayment { age := 70 } none = 20000 ∧ UkTax26.winterFuelPayment { age := 70 } (some { age := 70 }) = 10000 ∧ UkTax26.winterFuelPayment { age := 85 } none = 30000 ∧ UkTax26.winterFuelPayment { age := 85 } (some { age := 70 }) = 20000 ∧ UkTax26.winterFuelPayment { age := 85 } (some { age := 85 }) = 15000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_s55B_20261211.txt (sha256 7d69abc4c51c790d, offset 5470), in force: ITA 2007 s. 55B(4)(b), (5), legislation.gov.uk current text (2026-27; personal allowance 12 570 per s. 35, anchored by A2): "is 10% of the amount of personal allowance specified in section 35(1) for the tax year to which the reduction relates. (5)If the transferable amount calculated in accordance with subsection (4)(b) would otherwise not be a multiple of £10, it is to be rounded up to the nearest amount which is a multiple of £10.". Reviewed. -/
theorem anchor_UkTax26_Params_maTransferable : UkTax26.Params.maTransferable UkTax26.p2026 = 1260 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2004_s190_20261211.txt (sha256 451b4336b7421e71, offset 4321), in force: FA 2004 s. 190(4), legislation.gov.uk current text, in force 2026-27: "“The basic amount” is £3,600 or such greater amount as the Treasury may by order specify.". Reviewed. -/
theorem anchor_UkTax26_relievedContributions : UkTax26.relievedContributions UkTax26.p2026 { age := 40, rasGross := 10000 } = (0, 3600) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita2007_s35_20261211.txt (sha256 d880e2740f860329, offset 4153), in force: ITA 2007 s. 35(1)-(3), legislation.gov.uk text fetched 11 Dec 2026: 12 570, reduced by one-half of the excess over 100 000, rounded up to £1: "reduced by one-half of the excess". Reviewed. -/
theorem anchor_UkTax26_personalAllowance : UkTax26.personalAllowance UkTax26.p2026 10000000 = 12570 ∧ UkTax26.personalAllowance UkTax26.p2026 11000000 = 7570 ∧ UkTax26.personalAllowance UkTax26.p2026 12514000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2026_s90_20261211.txt (sha256 cd73e9e192688cdf, offset 2818), in force: Finance Act 2026 (c. 11) s. 90, TPDA 1979 Sch. 1 as substituted from 26.11.2025 (legislation.gov.uk enacted text): "| 1 Cigarettes | An amount equal to the higher of— (a) 16.5% of the retail price plus £353.50 per thousand cigarettes, or (b) £471.93 per thousand cigarettes.". Reviewed. -/
theorem anchor_UkGlobal_Y2026_Consumption_tobaccoNov25 : UkGlobal.Y2026.Consumption.tobaccoNov25.rates.map (fun r => (r.perUnitNum, r.adValoremBp, r.minNum)) = [(35350, 1650, 47193)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2026_s91_20261211.txt (sha256 de95fae144f2f351, offset 2809), in force: Finance Act 2026 (c. 11) s. 91, TPDA 1979 Sch. 1 as substituted from 1.10.2026: "| 1 Cigarettes | An amount equal to the higher of— (a) 16.5% of the retail price plus £394.09 per thousand cigarettes, or (b) £518.75 per thousand cigarettes.". Reviewed. -/
theorem anchor_UkGlobal_Y2026_Consumption_tobaccoOct26 : UkGlobal.Y2026.Consumption.tobaccoOct26.rates.map (fun r => (r.perUnitNum, r.adValoremBp, r.minNum)) = [(39409, 1650, 51875)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2026_s89_20261211.txt (sha256 0f03ddfcf1e84afb, offset 2908), in force: Finance Act 2026 (c. 11) s. 89, F(No. 2)A 2023 Sch. 7 Tables 1-2 as substituted from 1.2.2026 (cider rows not modelled): "Less than 3.5% | £9.96 | At least 3.5% but less than 8.5% | See Table 2 | At least 8.5% but not exceeding 22% | £30.62 | Exceeding 22% | £33.99 TABLE 2 | Description of alcoholic product (of an alcoholic strength of at least 3.5% but less than 8.5%) | Rate of duty per litre of alcohol in the product | (a) Still cider (b) Sparkling cider of an alcoholic strength not exceeding 5.5% | £10.39 | Beer |". Reviewed. -/
theorem anchor_UkGlobal_Y2026_Consumption_alcoholPence26 : UkGlobal.Y2026.Consumption.alcoholPence26 .beer 300 = 996 ∧ UkGlobal.Y2026.Consumption.alcoholPence26 .beer 500 = 2258 ∧ UkGlobal.Y2026.Consumption.alcoholPence26 .wine 500 = 2661 ∧ UkGlobal.Y2026.Consumption.alcoholPence26 .wine 1300 = 3062 ∧ UkGlobal.Y2026.Consumption.alcoholPence26 .spirits 2200 = 3062 ∧ UkGlobal.Y2026.Consumption.alcoholPence26 .spirits 4000 = 3399 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ukpga_1992_14_section_5_current_20261211.txt (sha256 632c64261535f136, offset 4655), in force: LGFA 1992 s. 5 (1), legislation.gov.uk latest version: "shall be in the proportion— 6: 7: 8: 9: 11: 13: 15: 18 where 6 is for dwellings listed in valuation band A". Reviewed. -/
theorem anchor_UkGlobal_Property_ctRatios : UkGlobal.Property.ctRatios = [6, 7, 8, 9, 11, 13, 15, 18] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ukpga_1992_14_section_5_current_20261211.txt (sha256 632c64261535f136, offset 5115), in force: LGFA 1992 s. 5 (2) (England), legislation.gov.uk latest version: "(2)The valuation bands for dwellings in England are set out in the following Table— | Range of values | Valuation band | Values not exceeding £40,000 | A | Values exceeding £40,000 but not exceeding £52,000 | B | Values exceeding £52,000 but not exceeding £68,000 | C | Values exceeding £68,000 but not exceeding £88,000 | D | Values exceeding £88,000 but not exceeding £120,000 | E | Values exceedin". Reviewed. -/
theorem anchor_UkGlobal_Property_ctBandLimits : UkGlobal.Property.ctBandLimits = [40000, 52000, 68000, 88000, 120000, 160000, 320000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ukpga_2016_24_section_99_current_20261211.txt (sha256 a60f7de7d3ff90f7, offset 5698), in force: Finance Act 2016 s. 99 (6), legislation.gov.uk latest version (allowance 15 000 of s. 100 passed as argument): "(6)For the purposes of this section the “relevant percentage” is 0.5%.". Reviewed. -/
theorem anchor_UkGlobal_Social_apprenticeshipLevy : UkGlobal.Social.apprenticeshipLevy 4000000 15000 = 5000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ukpga_2007_3_section_24A_current_20261211.txt (sha256 e489b187b22d8616, offset 3852), in force: ITA 2007 s. 24A (5), legislation.gov.uk latest version: "(5)Amount B is— (a)£50,000, or (b)if more, 25% of the taxpayer's adjusted total income for the tax year". Reviewed. -/
theorem anchor_UkGlobal_Cover_lossCap : UkGlobal.Cover.lossCap Lean.Json.null 0 = 50000 := by decide +kernel
