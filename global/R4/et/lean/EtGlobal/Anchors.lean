import EtGlobal.Capital
import EtGlobal.Corporate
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
