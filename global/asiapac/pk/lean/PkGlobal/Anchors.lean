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
