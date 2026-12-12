import ZaGlobal.Corporate
import ZaGlobal.Y2026.Pit

/-!
# ZaGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sars_rates_individuals_20261211.txt (sha256 fdb3bb39c5fc57a3, offset 1573), in force: SARS, Rates of Tax for Individuals (sars.gov.za, updated 28.10.2026), 2027 tax year (1 March 2026 - 28 February 2027), Budget 25.2.2026 (Rates and Monetary Amounts Act); official authority publication, the Act itself not saved: 18 / 26 / 31 / 36 / 39 / 41 / 45 % at 245 100 / 383 100 / 530 200 / 695 800 / 887 000 / 1 878 600 (fixed amounts agree): "2027 tax year (1 March 2026 – 28 February 2027) 25 February 2026 – See changes: | Taxable income (R) | Rates of tax (R) | Not exceeding R245 100 | 18% of taxable income | 245 101 – 383 100 | 44 118 + 26% of taxable income above 245 100 | 383 101 – 530 200 | 79 998 + 31% of taxable income above 383 100 | 530 201 – 695 800 | 125 599 + 36% of taxable income above 530 200 | 695 801 – 887 000 | 185 215". Reviewed. -/
theorem anchor_ZaGlobal_Y2026_Pit_sched26 : ZaGlobal.Y2026.Pit.sched26 = TaxKernel.Schedule.ofList [(0, 1800), (245100, 2600), (383100, 3100), (530200, 3600), (695800, 3900), (887000, 4100), (1878600, 4500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sars_rates_individuals_20261211.txt (sha256 fdb3bb39c5fc57a3, offset 3523), in force: SARS, Rates of Tax for Individuals (sars.gov.za, updated 28.10.2026), 2027 tax year (1 March 2026 - 28 February 2027), Budget 25.2.2026 (Rates and Monetary Amounts Act); official authority publication, the Act itself not saved, Tax Rebates 2027: primary 17 820, secondary 9 765, tertiary 3 249: "Tax Rebates 25 February 2026 – See changes: | Tax Rebate | | | | | | | 2027 | 2026 | 2025 | 2024 | 2023 | Primary | R17 820 | R17 235 | R17 235 | R17 235 | R16 425 | Secondary (65 and older) | R9 765 | R9 444 | R9 444 | R9 444 | R9 000 | Tertiary (75 and older) | R3 249". Reviewed. -/
theorem anchor_ZaGlobal_Y2026_Pit_rebate26 : ZaGlobal.Y2026.Pit.rebate26 40 = 17820 ∧ ZaGlobal.Y2026.Pit.rebate26 65 = 17820 + 9765 ∧ ZaGlobal.Y2026.Pit.rebate26 75 = 17820 + 9765 + 3249 ∧ ZaGlobal.Y2026.Pit.rebate26 64 = 17820 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sars_rates_companies_20261211.txt (sha256 f8a2c3ec534aa2f3, offset 2358), in force: SARS, Companies, Trusts and Small Business Corporations (sars.gov.za, Budget 25.2.2026, read 2026-12-11): SBC years ending 1.4.2026-31.3.2027: 0 % to 99 000, 7 %, 18 620 + 21 % above 365 000, 57 470 + 27 % above 550 000 (LAW FIX A8: the 2026 key used the 95 750 table): "Small Business Corporations (SBC) 25 February 2026 – See changes: Years of assessment ending any date between 1 April 2026 and 31 March 2027 | Taxable Income (R) | Rate of Tax (R) | Not exceeding 99 000 | 0% of taxable income | 99 001– 365 000 | 7% of taxable income above 99 000 | 365 001 – 550 000 | 18 620 + 21% of taxable income above 365 000 | 550 001 and above | 57 470 + 27% of the amount abov". Reviewed. -/
theorem anchor_ZaGlobal_sbcSched26 : ZaGlobal.sbcSched26 = TaxKernel.Schedule.ofList [(0, 0), (99000, 700), (365000, 2100), (550000, 2700)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sars_rates_turnover_tax_20261211.txt (sha256 5e7e00572a116619, offset 1401), in force: SARS, Turnover Tax (sars.gov.za, read 2026-12-11), 2027 tax year: 0 % to 600 000, 1 %, 3 500 + 2 % above 950 000, 12 500 + 3 % above 1 400 000 (LAW FIX A8: the 2026 key used the 335 000 table): "2027 (1 March 2026 – 28 February 2027) – See changes from last year: | Taxable turnover (R)​ | ​Rate of tax (R)​ | 1 – 600 000 | ​0% of taxable turnover | ​600 001 – 950 000 | ​1% of taxable turnover above 600 000 | ​950 001 – 1400 000 | ​3 500 + 2% of taxable turnover above 950 000 | ​1401 001 and above | ​12 500 + 3% of taxable turnover above 1400 000". Reviewed. -/
theorem anchor_ZaGlobal_turnoverTaxSched26 : ZaGlobal.turnoverTaxSched26 = TaxKernel.Schedule.ofList [(0, 0), (600000, 100), (950000, 200), (1400000, 300)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sars_rates_companies_20261211.txt (sha256 f8a2c3ec534aa2f3, offset 1672), in force: SARS Companies page: 27 % for years of assessment ending 1.4.2026-31.3.2027 (and the two years before): "2027 | 27% | 1 April 2025 to 31 March 2026 | 27% | 1 April 2024 to 31 March 2025 | 27%". Reviewed. -/
theorem anchor_ZaGlobal_citR : ZaGlobal.citR.sched = TaxKernel.Schedule.flat 2700 := by decide
