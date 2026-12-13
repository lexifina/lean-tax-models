import EtGlobal.Capital
import EtGlobal.Consumption
import EtGlobal.Corporate
import EtGlobal.Other
import EtGlobal.Social
import EtGlobal.Y2026.Req97Proc1395

/-!
# EtGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et_proc1395_2025.txt (sha256 e624e4df881456ec, offset 28811), in force: Income Tax (Amendment) Proclamation No. 1395/2025, Federal Negarit Gazette No. 64 (1 September 2025; an archived copy of the MoR PDF), English column, Category B gross-sales tax table (art. 50 (3) as renumbered): 2 / 3 / 5 / 7 / 9 % to 100 000 / 500 000 / 1 000 000 / 1 500 000 / below 2 000 000; band edges: "0 – 100,000 2% 0 – 100,000 2% 100,001 – 500,000 3% 100,001 – 500,000 3% 500,001 – 1,000,000 5% 500,001 – 1,000,000 5% 1,000,001 – 1,500,000 7% 1,000,001 – 1,500,000 7% 1,500,001 – 2,000,000 9% 1,500,001 – less than 9%". Reviewed. -/
theorem anchor_EtGlobal_Y2026_Req97Proc1395_grossSalesRateBp : [100000, 100001, 500000, 500001, 1000000, 1000001, 1500000, 1500001, 1999999].map EtGlobal.Y2026.Req97Proc1395.grossSalesRateBp = [200, 300, 300, 500, 500, 700, 700, 900, 900] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et_proc1395_2025.txt (sha256 e624e4df881456ec, offset 20501), in force: Income Tax (Amendment) Proclamation No. 1395/2025, Federal Negarit Gazette No. 64 (1 September 2025; an archived copy of the MoR PDF), English column, new art. 23 (2) a): minimum alternative tax 2,5 % of turnover: "2/ The minimum tax under this አነስተኛ ግብር የሚከፈሇው Article shall be tax at a rate of: በሚከተሇው የማስከፈያ መጣኔ ይሆናሌ፦ ሀ) የማናቸውም ዴርጅት ወይም a) 2.5% of the turnover of a body". Reviewed. -/
theorem anchor_EtGlobal_Y2026_Req97Proc1395_matGross : EtGlobal.Y2026.Req97Proc1395.matGross 1000000 = 25000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et_proc1395_2025.txt (sha256 e624e4df881456ec, offset 62667), in force: Income Tax (Amendment) Proclamation No. 1395/2025, Federal Negarit Gazette No. 64 (1 September 2025; an archived copy of the MoR PDF), English column, art. 97 (1): 3 % domestic withholding (the 30 % rate without TIN is not anchored here): "withhold tax by a directive of the ሇሚከተለት ግብይቶች ከሚፈጽሙት Authority, shall withhold tax at a ጠቅሊሊ ክፍያ ሊይ 3% (ሶስት በመቶ) rate of 3% (Three percent)". Reviewed. -/
theorem anchor_EtGlobal_Y2026_Req97Proc1395_domesticWhtRateBp : EtGlobal.Y2026.Req97Proc1395.domesticWhtRateBp true = 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et_proc1395_2025.txt (sha256 e624e4df881456ec, offset 33744), in force: Income Tax (Amendment) Proclamation No. 1395/2025 (Negarit Gazette No. 64): resident dividend income 15 % (the last dated period of the model): "1/ A resident of Ethiopia who derives ገቢ ያገኘ እንዯሆነ፡- a royalty shall be liable for income tax at the rate of: ሀ) በጠቅሊሊ የሮያሌቲ ክፍያ ሊይ 10% a) 10% (Ten percent) on the (አስር በመቶ)፤ ወይም gross amount of the royalty; and ሇ) የሮያሌቲ ገቢው የተገኘው ከኪነጥበብ b) 5% (Five percent) in the case ወይም ከባህሊዊ ስራ ከሆነ 5% of royalties related to art and (አምስት በመቶ)፤ የገቢ ግብር culture. የመክፈሌ ግዳታ አሇበት። “፪/ በኢትዮጵያ ነዋሪ ያሌሆነ ሰው በቋሚነት “2/". Reviewed. -/
theorem anchor_EtGlobal_divTaxPeriods : (EtGlobal.divTaxPeriods.getLast?).map (·.rateBp) = some 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et_proc1395_2025.txt (sha256 e624e4df881456ec, offset 20501), in force: Proclamation No. 1395/2025 new art. 23 (2) a): minimum alternative tax 2,5 % of turnover: "2/ The minimum tax under this አነስተኛ ግብር የሚከፈሇው Article shall be tax at a rate of: በሚከተሇው የማስከፈያ መጣኔ ይሆናሌ፦ ሀ) የማናቸውም ዴርጅት ወይም a) 2.5% of the turnover of a body". Reviewed. -/
theorem anchor_EtGlobal_minT : EtGlobal.minT.bp = 250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et_vat1341_2024.txt (sha256 63ab1eaa25ba9b92, offset 34396), in force: Value Added Tax Proclamation No. 1341/2024 art. 7 (2) (b), in force from 21 August 2024; in force 2026: "b) in any other case 15 percent" -- text 15 x 100 = 1500. Reviewed.C. -/
theorem anchor_EtGlobal_vatX_standard : (EtGlobal.vatX.standard) = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et_exc1287_2023_full.ocr.txt (sha256 cbc9b60ed39cbfba, offset 13737), in force: Excise Tax (Amendment) Proclamation No. 1287/2023 First Schedule, in force 2026 (OCR of official MoR scan; also printed: 2203.0000 beer 40% or 11 Birr/l, 2204.10-2205.90 wine below 75% local content 40%, 2208.20-2208.70 spirits 80%, 2202.1000 sweetened waters 25%, 2402.2000 cigarettes 30% + 8 Birr per pack of 20): "Kerosene, Benzene and Diesel Oils 15%". Reviewed.C. -/
theorem anchor_EtGlobal_accises_o4c : EtGlobal.accises.map (·.advBp) = [4000, 4000, 8000, 2500, 3000, 1500, 1500] ∧ EtGlobal.accises.map (·.perUnitNum) = [0, 0, 0, 0, 400, 0, 0] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et_proc979_2016.txt (sha256 1f1abd0f57f63463, offset 24746), in force: Federal Income Tax Proclamation No. 979/2016 art. 19 (1) (30 percent), not amended by Proclamation 1395/2025; in force 2026: "በድርጅት ላይ ተፈፃሚ የሚሆነው የንግድ ሥራ ገቢ የግብር መጣኔ ሰላሳ በመቶ (፴%)". Reviewed.C. -/
theorem anchor_EtGlobal_citR_o4c : EtGlobal.citR.sched = TaxKernel.Schedule.flat (30 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et_proc1395_2025.txt (sha256 e624e4df881456ec, offset 31098), in force: Proclamation No. 1395/2025 new art. 52 (2) (royalty 10%, dividend 15%, interest 10%, management or technical fee 15%), from 7 August 2025; in force 2026: "and royalty, 10% (Ten percent) አምስት በመቶ) እና የሮያሌቲ of the gross amount of the 10% (አስር በመቶ)፤ premium and royalty; ሇ) በትርፍ ዴርሻ በጠቅሊሊ ገቢ ሊይ b) for a dividend, 15% (Fifteen 15% (አስራ አምስት በመቶ)፤ percent) of the gross amount of the dividend; ሏ) በወሇዴ ጠቅሊሊ ገቢ ሊይ 10% c) for intere". Reviewed.C. -/
theorem anchor_EtGlobal_whtD_o4c : (EtGlobal.whtD.filter (·.validFrom == "2025-08-07")).map (·.rule.rateBp) = [1000, 1500, 1000, 1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et_proc979_2016.txt (sha256 1f1abd0f57f63463, offset 27877), in force: Federal Income Tax Proclamation No. 979/2016 art. 23 (2) (a) (2 percent above the NBE inter-bank rate), not amended by Proclamation 1395/2025; in force 2026: "ከሚታሰብ የወለድ መጣኔ 2% (ሁለት በመቶ) የሚበልጥ". Reviewed.C. -/
theorem anchor_EtGlobal_etInterestMarginBp_o4c : EtGlobal.etInterestMarginBp = 2 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et_stamp110_1998.txt (sha256 2a8862963d1e1ed3, offset 27403), in force: Stamp Duty Proclamation No. 110/1998 Schedule item 13; Proclamation 612/2008 does not amend the Schedule; in force 2026: "13 Register title to property on value 2%". Reviewed.C. -/
theorem anchor_EtGlobal_stampTitleBp_o4c : EtGlobal.stampTitleBp = 2 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/et_poessa1268_2022.txt (sha256 5e6290fc8fb32ead, offset 13919), in force: Private Organization Employees' Pension Proclamation No. 1268/2022 art. 10 (1), in force 2026: "1/ by the employer, 11%;". Reviewed.C. -/
theorem anchor_EtGlobal_poessaEmployerBp_o4c : EtGlobal.poessaEmployerBp = 11 * 100 := by decide
