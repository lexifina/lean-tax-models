import PkGlobal.Capital
import PkGlobal.Consumption
import PkGlobal.Corporate
import PkGlobal.CxeConcepts
import PkGlobal.Property
import PkGlobal.SourceOfFundsConcepts
import PkGlobal.Y2026.Corporate
import PkGlobal.Y2026.Pit
import PkGlobal.Y2026.Req74BonusSharesCgt
import PkGlobal.Y2026.Super

/-!
# PkGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ito2001_fbr_upto20260630_20261211.txt (sha256 2998eb0298b33c9a, offset 1237802), in force: Income Tax Ordinance 2001, FBR Income Tax Manual Part I amended up to 30 June 2026, First Schedule Part I Division I clause (1A) salaried table as substituted by the Finance Act 2026 (tax year 2027, from 1 July 2026): 0 / 1 / 11 / 20 / 25 / 29 / 32 / 35 % at 0,6 / 1,2 / 2,2 / 3,2 / 4,1 / 5,6 / 7 m (fixed amounts 6 000 / 116 000 / 316 000 / 541 000 / 976 000 / 1 424 000 agree): "TABLE S. No. Taxable Income Rate of Tax (1) (2) (3) 1. Where taxable income does not 0% exceed Rs. 600,000/ - 2. Where taxable income exceeds 1% of the amount exceeding Rs. 600,000 but does not Rs. 600,000/ - exceed Rs. 1,200,000/ - 3. Where taxable income exceeds Rs. 6,000 + 11% of the amount Rs. 1,200,000/ - but does not exceeding Rs. 1,200,000/ - exceed Rs. 2,200,000/ - .. 1 Table substituted by the ". Reviewed. -/
theorem anchor_PkGlobal_Y2026_Pit_salaried26 : PkGlobal.Y2026.Pit.salaried26 = TaxKernel.Schedule.ofList [(0, 0), (600000, 100), (1200000, 1100), (2200000, 2000), (3200000, 2500), (4100000, 2900), (5600000, 3200), (7000000, 3500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ito2001_fbr_upto20260630_20261211.txt (sha256 2998eb0298b33c9a, offset 1243824), in force: ITO 2001 First Schedule Part I Division II as substituted by the Income Tax (Amendment) Act 2025, FBR Manual to 30.06.2026: banking company 42 % for tax year 2027 onwards (44 / 43 % for 2025 / 2026), small company 20 %, any other 29 %: "Rates of Tax for Companies The rate of tax imposed on the taxable income of a company shall be as set out in the following Table, namely:- 1 [Type of Rate of Tax Company (1) (2) Banking Tax Year Tax Year 2026 Tax Year 2027 and Company 2025 onwards 44% 43% 42% Small 20% Company Any other .. 29%] company". Reviewed. -/
theorem anchor_PkGlobal_Y2026_rateOf26 : PkGlobal.Y2026.rateOf26 { flags := ["bank"] } = 4200 ∧ PkGlobal.Y2026.rateOf26 { flags := ["smallCompany"] } = 2000 ∧ PkGlobal.Y2026.rateOf26 {} = 2900 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ito2001_fbr_upto20260630_20261211.txt (sha256 2998eb0298b33c9a, offset 1336126), in force: ITO 2001 First Schedule Part IV Division X as substituted by the Finance Act 2026 (from 1 July 2026): 2,75 %: "1 [Division X Advance tax on sale or transfer of immovable property The rate of tax to be collected under section 236C shall be 2.75% of the gross amount of the consideration received.]". Reviewed. -/
theorem anchor_PkGlobal_Y2026_pk236C26 : (PkGlobal.Y2026.pk236C26.rates.getLast?).map (·.topBp) = some 275 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ito2001_fbr_upto20260630_20261211.txt (sha256 2998eb0298b33c9a, offset 1343676), in force: ITO 2001 First Schedule Part IV Division XVIII as substituted by the Finance Act 2026: 1,25 %: "Division XVIII Advance tax on purchase of immovable property The rate of tax to be collected under section 236K shall be 1.25% of the fair market value of the immovable property.]". Reviewed. -/
theorem anchor_PkGlobal_Y2026_pk236K26 : (PkGlobal.Y2026.pk236K26.rates.getLast?).map (·.topBp) = some 125 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ito2001_fbr_upto20260630_20261211.txt (sha256 2998eb0298b33c9a, offset 1266396), in force: Income Tax Ordinance 2001, FBR consolidation up to 30.6.2026 (incl. Finance Act 2026): First Schedule Part I Division VII: 15 % for securities acquired on or after 1.7.2024; 12.5 % for 1.7.2013-30.6.2022; 0 % before 1.7.2013; 15 % in the first holding year for 2022-2024 acquisitions (per mille): "Rate of Tax on disposal on disposal of securities acquired on of securities or after 1st day of July, acquired 2024 between 1st day of July, .. 2022 and 30th June, 2024 (both dates inclusive) (1) (2) (3) (4) 1. Where the holding 15% 15% for persons period does not appearing on the Active exceed one year Taxpayers’ List on the 2. Where the holding 12.5% date of acquisition and period exceeds one th". Reviewed. -/
theorem anchor_PkGlobal_Y2026_Req74BonusSharesCgt_cgtRatePermille : PkGlobal.Y2026.Req74BonusSharesCgt.cgtRatePermille "2024-07-01" "2026-01-01" = 15 * 10 ∧ PkGlobal.Y2026.Req74BonusSharesCgt.cgtRatePermille "2015-01-01" "2026-01-01" = 125 ∧ PkGlobal.Y2026.Req74BonusSharesCgt.cgtRatePermille "2010-01-01" "2026-01-01" = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ito2001_fbr_upto20260630_20261211.txt (sha256 2998eb0298b33c9a, offset 1249326), in force: Income Tax Ordinance 2001, FBR consolidation up to 30.6.2026 (incl. Finance Act 2026): First Schedule Part I Division IIB (Finance Act 2026, tax year 2027): fertilizer / banking / qualifying persons 10 % above Rs 150 million, other persons 8 % above Rs 500 million (bp): "Income of a person, engaged in 10% of the income deriving income from sale of any kind of fertilizer, exceeding Rs. 150 million. 4. .. Income of a person other than those mentioned in S. No. 1, 2 and 3, 8% of the income] exceeding Rs. 500 million". Reviewed. -/
theorem anchor_PkGlobal_Y2026_Super_rateFor : PkGlobal.Y2026.Super.rateFor true 150000001 = 10 * 100 ∧ PkGlobal.Y2026.Super.rateFor true 150000000 = 0 ∧ PkGlobal.Y2026.Super.rateFor false 500000001 = 8 * 100 ∧ PkGlobal.Y2026.Super.rateFor false 500000000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pk_ito2001_fbr_upto2025-07-31_20261127.txt (sha256 6c3d97fcf05ce239, offset 1161238), in force: Income Tax Ordinance 2001, FBR consolidation amended up to 31 July 2025 (tax year 2026; FBR PDF, copied by A25 from exchange/law/PK + ARCHIVE_INDEX, text by pdftotext), First Schedule Part I Division II (Income Tax (Amendment) Act 2025): banking company TY 2026 43 %, small company 20 %, any other company 29 %: "Banking Company Rate of Tax Tax Year 2025 44% Tax Year 2026 43% Small Company Any other company (2) Tax Year 2027 and onwards 42% 20% 29%". Reviewed. -/
theorem anchor_PkGlobal_Corporate_rateOf_a25 : PkGlobal.Corporate.rateOf { flags := ["bank"] } = 43 * 100 ∧ PkGlobal.Corporate.rateOf { flags := ["smallCompany"] } = 20 * 100 ∧ PkGlobal.Corporate.rateOf {} = 29 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pk_ito2001_fbr_upto2025-07-31_20261127.txt (sha256 6c3d97fcf05ce239, offset 1194589), in force: Income Tax Ordinance 2001, FBR consolidation amended up to 31 July 2025 (tax year 2026; FBR PDF, copied by A25 from exchange/law/PK + ARCHIVE_INDEX, text by pdftotext), First Schedule Part I Division IX (s. 113 minimum tax) row 4: in all other cases 1.25 % of turnover (TY 2026; the general row is unchanged in TY 2027): "In all other cases. 0.25% 4. 1.25%". Reviewed. -/
theorem anchor_PkGlobal_Corporate_minimum113Rate_a25 : PkGlobal.Corporate.minimum113Rate false {} = 125 ∧ PkGlobal.Corporate.minimum113Rate true {} = 125 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pk_ito2001_fbr_upto2025-07-31_20261127.txt (sha256 6c3d97fcf05ce239, offset 1249301), in force: Income Tax Ordinance 2001, FBR consolidation amended up to 31 July 2025 (tax year 2026; FBR PDF, copied by A25 from exchange/law/PK + ARCHIVE_INDEX, text by pdftotext), First Schedule Part IV Division X as substituted by the Finance Act 2025 (from 1.7.2025): 4.5 % to Rs 50 m, 5 % to Rs 100 m, 5.5 % above (the version from 1.7.2025; the FA 2026 flat 2.75 % from 1.7.2026 is the separate pk236C26): "Where the gross amount of the consideration received exceeds Rs. 100 million 1 Tax Rate (3) 4.5% 5% 5.5%]". Reviewed. -/
theorem anchor_PkGlobal_Property_pk236C_a25 : ((PkGlobal.Property.pk236C.rates.getLast?).map (fun r => (r.ceilings, r.topBp))) = (some ([(50000000, 450), (100000000, 500)], 550) : Option (List (Int × Int) × Int)) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pk_ito2001_fbr_upto2025-07-31_20261127.txt (sha256 6c3d97fcf05ce239, offset 1257791), in force: Income Tax Ordinance 2001, FBR consolidation amended up to 31 July 2025 (tax year 2026; FBR PDF, copied by A25 from exchange/law/PK + ARCHIVE_INDEX, text by pdftotext), First Schedule Part IV Division XVIII table substituted by the Finance Act 2025 (from 1.7.2025): 1.5 % to Rs 50 m, 2 % to Rs 100 m, 2.5 % above (the FA 2026 flat 1.25 % from 1.7.2026 is the separate pk236K26): "Where the fair market value exceeds Rs. 100 million 2.5%] 2 3 3 2%". Reviewed. -/
theorem anchor_PkGlobal_Property_pk236K_a25 : ((PkGlobal.Property.pk236K.rates.getLast?).map (fun r => (r.ceilings, r.topBp))) = (some ([(50000000, 150), (100000000, 200)], 250) : Option (List (Int × Int) × Int)) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pk_sta1990_fbr_upto2026-06-30_20261127.txt (sha256 f1b554f6b289820f, offset 64404), in force: Sales Tax Act 1990, FBR consolidation updated up to 30.06.2026 (FBR PDF from exchange/law/PK, copied by A25 as .gz + .pdf + text, + ARCHIVE_INDEX), s. 3 (1): sales tax at eighteen per cent: "there shall be charged, levied and paid a tax known as sales tax at the rate of 142 [eighteen] per cent of the value of". Reviewed. -/
theorem anchor_PkGlobal_Consumption_vat_a25 : PkGlobal.Consumption.vat.standard = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ito2001_fbr_upto20260630_20261211.txt (sha256 2998eb0298b33c9a, offset 84433), in force: s. 111 (4) (foreign remittance up to Rs 5 m not questioned), Income Tax Ordinance 2001, FBR consolidation amended up to 30 June 2026 (https://download1.fbr.gov.pk/Docs/2026724177725705IncomeTaxOrdinanace2001.pdf); same words in the consolidation to 31.7.2025 (tax year 2026): "not exceeding five million Rupees in a tax year that is en-cashed into rupees by a scheduled bank". Reviewed. -/
theorem anchor_PkGlobal_SourceOfFundsConcepts_remittanceLimit_o7 : PkGlobal.SourceOfFundsConcepts.remittanceLimit = 5000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ito2001_fbr_upto20260630_20261211.txt (sha256 2998eb0298b33c9a, offset 1558727), in force: First Schedule Part I Division III (b): dividend 15 % (cases other than (a)/(c)); test dividend 123 457 -> floor(0.15 x 123 457 = 18 518.55) = 18 518; Income Tax Ordinance 2001, FBR consolidation amended up to 30 June 2026 (https://download1.fbr.gov.pk/Docs/2026724177725705IncomeTaxOrdinanace2001.pdf); same words in the consolidation to 31.7.2025 (tax year 2026): "15% in the case of Real Estate Investment Trust and cases other than those mentioned in clauses". Reviewed. -/
theorem anchor_PkGlobal_Capital_fam0_o7 : (PkGlobal.Capital.fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 123457 }] } []).map (·.due) = [18518] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ito2001_fbr_upto20260630_20261211.txt (sha256 2998eb0298b33c9a, offset 1567264), in force: First Schedule Part I Division IV (royalty / fees for technical services of non-residents 15 %); dividend 15 % from Division III (b) ("15% in the case of Real Estate Investment Trust and cases other than those mentioned in clauses"); interest 10 % from Second Schedule Part II clause (5A) ("shall be 10% of the gross amount paid"); Income Tax Ordinance 2001, FBR consolidation amended up to 30 June 2026 (https://download1.fbr.gov.pk/Docs/2026724177725705IncomeTaxOrdinanace2001.pdf); same words in the consolidation to 31.7.2025 (tax year 2026): "shall be 15% of the gross amount of the royalty or fee for technical services". Reviewed. -/
theorem anchor_PkGlobal_Corporate_wht_o7 : PkGlobal.Corporate.wht.rules.map (·.rateBp) = [1500, 1500, 1500, 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pk_fea2005_fbr_upto2026-06-30.txt (sha256 4707f7876e64879f, offset 165457), in force: Federal Excise Act 2005, FBR consolidation updated up to 30-06-2026 (https://download1.fbr.gov.pk/Docs/20267171373633512FEDAct2005updatedupto30-06-2026.pdf), First Schedule Table I S. No. 9 Rs 16 500 per thousand where the printed retail price exceeds Rs 12 500 per thousand, S. No. 10 Rs [five thousand and fifty] otherwise; in force 2026; tests at the boundary: 20 sticks for Rs 251 (Rs 12 550 per thousand) -> 16 500, for Rs 250 (exactly 12 500, does not exceed) -> 5 050: "Locally produced cigarettes 24.02 if their on-pack printed retail price exceeds 3[twelve thousand five hundred] rupees per thousand cigarettes. Rupees 4[sixteen thousand five hundred] per thousand cigarettes". Reviewed. -/
theorem anchor_PkGlobal_Consumption_fedCigRate_o7 : PkGlobal.Consumption.fedCigRate { good := .cigarettes, amount := 251, quantity := 20000 } = 16500 ∧ PkGlobal.Consumption.fedCigRate { good := .cigarettes, amount := 250, quantity := 20000 } = 5050 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pk_fea2005_fbr_upto2026-06-30.txt (sha256 4707f7876e64879f, offset 165457), in force: Federal Excise Act 2005, FBR consolidation updated up to 30-06-2026 (https://download1.fbr.gov.pk/Docs/20267171373633512FEDAct2005updatedupto30-06-2026.pdf), First Schedule Table I S. No. 9 Rs 16 500 per thousand where the printed retail price exceeds Rs 12 500 per thousand, S. No. 10 Rs [five thousand and fifty] otherwise; in force 2026; tests: quantity 23 457 (23.457 sticks) for Rs 400: 16 500 x 23.457/1000 = 387.04 -> 387; for Rs 250: 5 050 x 23.457/1000 = 118.46 -> 118 (both floor): "Locally produced cigarettes 24.02 if their on-pack printed retail price exceeds 3[twelve thousand five hundred] rupees per thousand cigarettes. Rupees 4[sixteen thousand five hundred] per thousand cigarettes". Reviewed. -/
theorem anchor_PkGlobal_Consumption_fedCig_o7 : PkGlobal.Consumption.fedCig { good := .cigarettes, amount := 400, quantity := 23457 } = 387 ∧ PkGlobal.Consumption.fedCig { good := .cigarettes, amount := 250, quantity := 23457 } = 118 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ito2001_fbr_upto20260630_20261211.txt (sha256 2998eb0298b33c9a, offset 384036), in force: ITO 2001 s. 59AA (1) group of 100 % owned companies (minStakeBp 10000) and s. 61 (2) component C (b) (ii) company cap "(ii) a company, 1[twenty] per cent of the taxable income of the person for the year" (2000); FBR consolidation to 30.6.2026; the 29 % credit rate is the model's average-rate stand-in (not a printed figure, not pinned here); in force 2026: "Holding companies and subsidiary companies of 100% owned group may opt to be taxed as one fiscal unit.". Reviewed. -/
theorem anchor_PkGlobal_CxeConcepts_params26_o7 : PkGlobal.CxeConcepts.params26.grp.map (·.minStakeBp) = some 10000 ∧ PkGlobal.CxeConcepts.params26.don.map (·.creditBaseCapProfitBp) = some 2000 := by decide
