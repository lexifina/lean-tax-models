import UkGlobal.Consumption
import UkGlobal.Corporate
import UkGlobal.Cover
import UkGlobal.Cover2
import UkGlobal.Property
import UkGlobal.Social
import UkGlobal.Y2026.Consumption
import UkGlobal.Y2026.Other
import UkGlobal.Y2026.Pit.Household
import UkGlobal.Y2026.Pit.Params
import UkGlobal.Y2026.Pit.Person
import UkGlobal.Y2026.Req06VedNonCar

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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uk_fa2003_s55_gl_20261212.md (sha256 3e36f766503d33eb, offset 1219), in force: Finance Act 2003 s. 55 (1B) (legislation.gov.uk revised text from Global law united-kingdom-law@7f821a6; law/uk_fa2003_s55_gl_20261212.md + ARCHIVE_INDEX): Table A residential: 0 % to £125,000, 2 % to £250,000, 5 % to £925,000, 10 % to £1,500,000, 12 % above (the nil band of £125,000 as in force from 1 April 2025); the first-time buyer fields (Sch. 6ZA) not anchored here: "TABLE A: RESIDENTIALPart of relevant considerationRateSo much as does not exceed £125,0000%So much as exceeds £125,000 but does not exceed £250,0002%So much as exceeds £250,000 but does not exceed £925,0005%So much as exceeds £925,000 but does not exceed £1,500,00010%The remainder (if any)12%". Reviewed. -/
theorem anchor_UkGlobal_Property_d0_a22 : UkGlobal.Property.d0.sched = TaxKernel.Schedule.ofList [(0, 0), (125000, 2 * 100), (250000, 5 * 100), (925000, 10 * 100), (1500000, 12 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uk_fa2003_s55_gl_20261212.md (sha256 3e36f766503d33eb, offset 1512), in force: Finance Act 2003 s. 55 (1B) (legislation.gov.uk revised text from Global law united-kingdom-law@7f821a6; law/uk_fa2003_s55_gl_20261212.md + ARCHIVE_INDEX): Table B non-residential or mixed: 0 % to £150,000, 2 % to £250,000, 5 % above: "Table B: Non-residential or mixedRelevant considerationPercentageSo much as does not exceed £150,0000%So much as exceeds £150,000 but does not exceed £250,0002%The remainder (if any)5%". Reviewed. -/
theorem anchor_UkGlobal_Property_d1_a22 : UkGlobal.Property.d1.sched = TaxKernel.Schedule.ofList [(0, 0), (150000, 2 * 100), (250000, 5 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/uk_lgfa1992_s74_pit2025-04-01_legislation_20261128.txt (sha256 6c067b7eaf963767, offset 640), in force: Local Government Finance Act 1992 s. 74 (2) (legislation.gov.uk point in time 1.4.2025, up to date with all changes known to be in force on or before 27.11.2026; copied by A25 from exchange/law/UK + ARCHIVE_INDEX): Scottish bands A-G upper limits £27,000 / 35,000 / 45,000 / 58,000 / 80,000 / 106,000 / 212,000: "(2) The valuation bands for dwellings are set out in the following Table— Values not exceeding £27,000: A Values exceeding £27,000 but not exceeding £35,000: B Values exceeding £35,000 but not exceeding £45,000: C Values exceeding £45,000 but not exceeding £58,000: D Values exceeding £58,000 but not exceeding £80,000: E Values exceeding £80,000 but not exceeding £106,000: F Values exceeding £106,0". Reviewed. -/
theorem anchor_UkGlobal_Property_scottishBandLimits_a25 : UkGlobal.Property.scottishBandLimits = [27000, 35000, 45000, 58000, 80000, 106000, 212000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sscba_s9_20261212.txt (sha256 3358314cbee8316f, offset 10256), in force: SSCBA 1992 s. 9(2) 15 % (from 6.4.2025, in force 2026-27) with SS(C)R 2001 reg. 11(3A)(b) annual secondary threshold £5,000 (ssc2001_reg11_20261212.txt: "where the earnings period is a year, [ F24 £5,000 ]"); rate 1500 bp from 5 000; no ceiling. Not modelled: reliefs for under-21s/apprentices/veterans (s. 9(1A) 0 %), employment allowance: "the secondary percentage is [ F6 15% ]". Reviewed. -/
theorem anchor_O2_UkGlobal_Social_c0 : UkGlobal.Social.c0.sched = TaxKernel.Schedule.ofList [(0, 0), (5000, 1500)] ∧ UkGlobal.Social.c0.ceiling = -1 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2025_s13_20261212.txt (sha256 eed3407ebf1f96ae, offset 2849), in force: FA 2025 s. 13 (FY2026 main rate 25 %) and s. 14 (fa2025_s14_20261212.txt: "the standard small profits rate is 19%, and (b) the standard marginal relief fraction is 3/200ths."); CTA 2010 s. 18B/18D limits £50,000/£250,000. Marginal band rate 25 % + 3/200 x (250 000)/(200 000) = 26.5 % -> 2650 bp; 1900 bp to 50 000; 2500 bp above 250 000. Associated-company division of limits not modelled: "The main rate of corporation tax for that year is 25%.". Reviewed. -/
theorem anchor_O2_UkGlobal_Corporate_cit : UkGlobal.Corporate.cit.sched = TaxKernel.Schedule.ofList [(0, 1900), (50000, 2650), (250000, 2500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/itepa_s139_20261212.txt (sha256 88175b1c622003a0, offset 5583), in force: ITEPA 2003 s. 139(2) table and (3) "21% plus one percentage point for each 5 grams ... exceeds 75" max 37 %, as substituted by FA 2023 s. 11 for 2026-27 (model: lowAdd = 1 for 2026-27). Checks: 0 g->4; 1-50 g range 130->4, 70->7, 40->10, 30->14, 29->16; 52 g->17; 74 g->21; 75 g->21; 163 g->21+17=38 capped 37. Diesel 4 % supplement s. 141 handled in carPctOf: "Car with CO 2 emissions figure of 0 4% Car with CO 2 emissions figure of 1–50 As follows Car with electric range figure of 130 or more 4% Car with electric range figure of 70–129 7% Car with electric range figure of 40–69 10% Car with electric range figure of 30–39 14% Car with electric range figure of less than 30 16% Car with CO 2 emissions figure of 51–54 17% Car with CO 2 emissions figure of 5". Reviewed. -/
theorem anchor_O2_UkGlobal_Cover_carPct : [UkGlobal.Cover.carPct 1 0 0, UkGlobal.Cover.carPct 1 30 130, UkGlobal.Cover.carPct 1 30 70, UkGlobal.Cover.carPct 1 30 40, UkGlobal.Cover.carPct 1 30 30, UkGlobal.Cover.carPct 1 30 29, UkGlobal.Cover.carPct 1 52 0, UkGlobal.Cover.carPct 1 74 0, UkGlobal.Cover.carPct 1 75 0, UkGlobal.Cover.carPct 1 163 0] = [4, 4, 7, 10, 14, 16, 17, 21, 21, 37] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/si2023_1250_20261212.txt (sha256 619347d2dce096a1, offset 6721), in force: SI 2023/1250 (NDR Chargeable Amounts, England) reg. 2 condition "is not more than £15,000" and reg. 3: full relief to £12,000, tapering to nil at £15,000; in force 2026-27 (England only, billing authorities in England). Checks: 12 000 -> 10000 bp, 15 000 -> 0, 13 500 -> 5000 (linear taper; the reg. 3(3) formula is an image not in the text: midpoint not text-checked). Not modelled: one-hereditament condition (input flag smallBusinessRateRelief): "Where A, in relation to the hereditament, is not more than £12,000, E is 5,000,000.". Reviewed. -/
theorem anchor_O2_UkGlobal_Cover_sbrrBp : [UkGlobal.Cover.sbrrBp 12000, UkGlobal.Cover.sbrrBp 15000, UkGlobal.Cover.sbrrBp 13500, UkGlobal.Cover.sbrrBp 20000] = [10000, 0, 5000, 0] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vera1994_sch1_current_20261211.txt (sha256 3427a17a6c78403d, offset 29705), in force: VERA 1994 Sch. 1 as amended by FA 2026 s. 92 (legislation.gov.uk current text fetched 2026-12-11); rates for licences taken out from 1 April 2026, in force 2026-27; para 1GC Table 1 first-licence rates: "Table 1 - vehicles other than higher rate diesel vehicles | [F55CO2 Emissions Figure | | (1) | (2) | (3) | Exceeding or, in the first row, equal to | Not exceeding | Rate | g/km | g/km | £ | 0 | 0 | 10 | 0 | 50 | 115 | 50 | 75 | 135 | 75 | 90 | 280 | 90 | 100 | 365 | 100 | 110 | 405 | 110 | 130 | 455 | 130 | 150 | 560 | 150 | 170 | 1410 | 170 | 190 | 2270 | 190 | 225 | 3420 | 225 | 255 | 4850 | 25". Reviewed. -/
theorem anchor_O2_UkGlobal_Y2026_Other_first26_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ([0, 1, 50, 51, 75, 76, 90, 91, 100, 101, 110, 111, 130, 131, 150, 151, 170, 171, 190, 191, 225, 226, 255, 256].map fun (g : Int) => UkGlobal.Y2026.Other.first26.amount g) == [10, 115, 115, 135, 135, 280, 280, 365, 365, 405, 405, 455, 455, 560, 560, 1410, 1410, 2270, 2270, 3420, 3420, 4850, 4850, 5690]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vera1994_sch1_current_20261211.txt (sha256 3427a17a6c78403d, offset 17845), in force: VERA 1994 Sch. 1 as amended by FA 2026 s. 92 (legislation.gov.uk current text fetched 2026-12-11); rates for licences taken out from 1 April 2026, in force 2026-27; para 1B table (cars first registered 1.3.2001-31.3.2017): "| 0 | 100 | 20 | 100 | 110 | 20 | 110 | 120 | 35 | 120 | 130 | 170 | 130 | 140 | 200 | 140 | 150 | 225 | 150 | 165 | 275 | 165 | 175 | 325 | 175 | 185 | 360 | 185 | 200 | 410 | 200 | 225 | 445 | 225 | 255 | 760 | 255 | — | 790]". Reviewed. -/
theorem anchor_O2_UkGlobal_Y2026_Other_t1B26_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ([100, 101, 110, 111, 120, 121, 130, 131, 140, 141, 150, 151, 165, 166, 175, 176, 185, 186, 200, 201, 225, 226, 255, 256].map fun (g : Int) => UkGlobal.Y2026.Other.t1B26.amount g) == [20, 20, 20, 35, 35, 170, 170, 200, 200, 225, 225, 275, 275, 325, 325, 360, 360, 410, 410, 445, 445, 760, 760, 790]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vera1994_sch1_current_20261211.txt (sha256 3427a17a6c78403d, offset 18227), in force: VERA 1994 Sch. 1 as amended by FA 2026 s. 92 (legislation.gov.uk current text fetched 2026-12-11); rates for licences taken out from 1 April 2026, in force 2026-27; para 1B: last two rows 445 for cars first registered before 23.3.2006: "before 23 March 2006 [F33as if, in column (3), in the last two rows, “445” were substituted for “760” and “790”.]". Reviewed. -/
theorem anchor_O2_UkGlobal_Y2026_Other_t1B06_26_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ([100, 101, 225, 226, 255, 256].map fun (g : Int) => UkGlobal.Y2026.Other.t1B06_26.amount g) == [20, 20, 445, 445, 445, 445]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vera1994_sch1_current_20261211.txt (sha256 3427a17a6c78403d, offset 5724), in force: VERA 1994 Sch. 1 as amended by FA 2026 s. 92 (legislation.gov.uk current text fetched 2026-12-11); rates for licences taken out from 1 April 2026, in force 2026-27; para 1(2) £375, 1(2A) £230 (<=1,549 cc or electric); via motorcycle >450 kg route: "cubic centimetres], the] general rate is [F7£375]. [F8(2A)In the case of [F9an electrically propelled [F10, or zero-emission,] vehicle or] a vehicle having an engine with a cylinder capacity not exceeding [F111,549 cubic centimetres], the general rate is [F12£230].]". Reviewed. -/
theorem anchor_O2_UkGlobal_Y2026_Req06VedNonCar_evalGeneralRate_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard UkGlobal.Y2026.Req06VedNonCar.amt? { kind := "motorcycle", engineCcm := 1549, massKg := 500, fuel := .petrol, firstRegYear := 2023 } == some 230 && UkGlobal.Y2026.Req06VedNonCar.amt? { kind := "motorcycle", engineCcm := 1550, massKg := 500, fuel := .petrol, firstRegYear := 2023 } == some 375

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vera1994_sch1_current_20261211.txt (sha256 3427a17a6c78403d, offset 47118), in force: VERA 1994 Sch. 1 as amended by FA 2026 s. 92 (legislation.gov.uk current text fetched 2026-12-11); rates for licences taken out from 1 April 2026, in force 2026-27; Part II para 2(1), <= 450 kg: "(a)if the cylinder capacity of the engine does not exceed 150 cubic centimetres [F90or if the vehicle is electrically propelled] [F91or a zero-emission vehicle], [F92£27]; (b)if the vehicle is a motorbicycle and the cylinder capacity of the engine exceeds 150 cubic centimetres but does not exceed 400 cubic centimetres, [F93£59]; (c)if the vehicle is a motorbicycle and the cylinder capacity of the ". Reviewed. -/
theorem anchor_O2_UkGlobal_Y2026_Req06VedNonCar_evalMotorcycle_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [150, 151, 400, 401, 600, 601].map (fun (c : Int) => UkGlobal.Y2026.Req06VedNonCar.amt? { kind := "motorcycle", engineCcm := c, fuel := .petrol, firstRegYear := 2023 }) == [some 27, some 59, some 59, some 90, some 90, some 125]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vera1994_sch1_current_20261211.txt (sha256 3427a17a6c78403d, offset 41037), in force: VERA 1994 Sch. 1 as amended by FA 2026 s. 92 (legislation.gov.uk current text fetched 2026-12-11); rates for licences taken out from 1 April 2026, in force 2026-27; Part IB para 1J: £360 ordinary light goods vehicle; £140 pre-2011 electric van (2009 electric): "(a)if the vehicle is not a [F75pre-2007 or post-2008] lower-emission van [F76or a pre-2011 electric van], [F77£360]; (b)if the vehicle is a [F78pre-2007 or post-2008] lower-emission van [F79or a pre-2011 electric van], [F80£140].". Reviewed. -/
theorem anchor_O2_UkGlobal_Y2026_Req06VedNonCar_evalLgv_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard UkGlobal.Y2026.Req06VedNonCar.amt? { kind := "van", fuel := .diesel, firstRegYear := 2020 } == some 360 && UkGlobal.Y2026.Req06VedNonCar.amt? { kind := "van", fuel := .electric, firstRegYear := 2009 } == some 140
