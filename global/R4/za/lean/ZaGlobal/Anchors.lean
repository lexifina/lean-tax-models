import ZaGlobal.Consumption
import ZaGlobal.Corporate
import ZaGlobal.CxeConcepts
import ZaGlobal.HouseholdConcepts
import ZaGlobal.Other
import ZaGlobal.Social
import ZaGlobal.Transfers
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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sars_rates_turnover_tax_20261211.txt (sha256 5e7e00572a116619, offset 1401), in force: SARS 'Turnover Tax' rates page (fetched 11.12.2026): Sixth Schedule turnover tax rates for the 2027 year of assessment, 1.3.2026-28.2.2027 (the model's 2026 key); LAW FIX by A18: the 2026-year-of-assessment bands 335 000 / 500 000 / 750 000 were used before: "2027 (1 March 2026 – 28 February 2027) – See changes from last year: | Taxable turnover (R)​ | ​Rate of tax (R)​ | 1 – 600 000 | ​0% of taxable turnover | ​600 001 – 950 000 | ​1% of taxable turnover above 600 000 | ​950 001 – 1400 000 | ​3 500 + 2% of taxable turnover above 950 000 | ​1401 001 and above | ​12 500 + 3% of taxable turnover above 1400 000". Reviewed. -/
theorem anchor_ZaGlobal_CxeConcepts_params26 : (ZaGlobal.CxeConcepts.params26.turn.map (·.bands)) = some [(600000, 0), (950000, 1 * 100), (1400000, 2 * 100), ((-1), 3 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sars_rates_retirement-lump-sum-benefits_20261212.txt (sha256 e48d7cacf064e9f1, offset 5227), in force: SARS 'Retirement lump sum benefits' rates page (fetched 12.12.2026): the 2027 tax year (1.3.2026-28.2.2027) has no changes from the table printed for 2025; Income Tax Act Second Schedule retirement lump sum withdrawal / benefit table: "2027 tax year (1 March 2026 – 28 February 2027) – No changes. 2026 tax year (1 March 2025 – 28 February 2026) – No changes. 2025 tax year (1 March 2024 – 28 February 2025) – No changes from last year: Taxable income (R) Rate of tax 1 – 550 000 0% of taxable income 550 001 – 770 000 18% of taxable income above 550 000 770 001 – 1 155 000 39 600 + 27% of taxable income above 770 000 1 155 001 and ab". Reviewed. -/
theorem anchor_ZaGlobal_HouseholdConcepts_zaLump : ZaGlobal.HouseholdConcepts.zaLump = [(0, 0), (550000, 18 * 100), (770000, 27 * 100), (1155000, 36 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sars_securities-transfer-tax_20261213.txt (sha256 dfce08dc5693430e, offset 1764), in force: in force 2026: SARS Securities Transfer Tax page (updated 19/08/2026); STT Act 25 of 2007 s. 2 "at the rate of 0,25 per cent of the taxable amount". Check: listed share purchase 1,234,400 x 0.25 % = 3,086: "Securities tax is levied at the rate of 0,25%". Reviewed. -/
theorem anchor_O2_ZaGlobal_stt_doc : True := trivial
-- provenance: statute (STT Act s. 2, 0,25 %; 1,234,400 x 0.0025 = 3,086)
#guard ((ZaGlobal.stt.run [] ({ id := "h", household := { id := "h" }, purchases := [{ kind := .listedShares, price := 1234400 }] } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [3086]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sars_estate-duty_20261213.txt (sha256 60a56ee38b9ed9d1, offset 3878), in force: in force 2026: SARS Estate Duty page (fetched 2026-12-12): abatement R3.5 million, 20 % to R30 million, 25 % above; spouse deduction s. 4(q). Check: child 23,456,700 + sibling 15,000,000 + spouse 5,000,000 -> net 38,456,700 - 3,500,000 = 34,956,700; 20 % x 30,000,000 = 6,000,000 + 25 % x 4,956,700 = 1,239,175 -> 7,239,175. Not modelled: other s. 4 deductions beyond spouse and PBO: "rate of 20% on the first R30 million and at a rate of 25% on the dutiable value of the estate above R30 million". Reviewed. -/
theorem anchor_O2_ZaGlobal_estateDuty_doc : True := trivial
-- provenance: statute (Estate Duty Act s. 2, 4(q), 4A; SARS page: 20 %/25 %, R30m, R3.5m abatement; arithmetic in in_force)
#guard ((ZaGlobal.estateDuty.run [] ({ id := "h", household := { id := "h" }, transfers := [{ kind := .inheritance, value := 23456700, relation := .child }, { kind := .inheritance, value := 15000000, relation := .sibling }, { kind := .inheritance, value := 5000000, relation := .spouse }] } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [7239175]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sars_skills-development-levy_20261213.txt (sha256 083591e508913dae, offset 3329), in force: in force 2026: SARS SDL page (fetched 2026-12-12): 1 % of salaries; employers with remuneration not exceeding R500 000 over the next 12 months exempt (SDL Act s. 3(1)(b), 4(b)). Checks: company payroll 1,234,500 -> 12,345; payroll 500,000 -> exempt (not exceeding R500 000); 500,100 -> 5,001: "1% of the total amount paid in salaries to employees". Reviewed. -/
theorem anchor_O2_ZaGlobal_sdlLevy_doc : True := trivial
-- provenance: statute (SDL Act s. 3(1)(b) 1 %, s. 4(b) R500 000 exemption)
#guard ((ZaGlobal.sdl.run [] (match Lean.Json.parse "{\"id\": \"c\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"company\", \"company\": {\"payroll\": 1234500, \"employees\": 7}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default) []).map (·.due)) == [12345] && ((ZaGlobal.sdl.run [] (match Lean.Json.parse "{\"id\": \"c\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"company\", \"company\": {\"payroll\": 500000, \"employees\": 3}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default) []).map (·.due)) == [] && ((ZaGlobal.sdl.run [] (match Lean.Json.parse "{\"id\": \"c\", \"schema\": \"global/2.0\", \"year\": 2026, \"entity\": \"company\", \"company\": {\"payroll\": 500100, \"employees\": 3}}" with | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default) []).map (·.due)) == [5001]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sars_unemployment-insurance-fund_20261213.txt (sha256 f5fa09b2d35983d1, offset 3974), in force: in force 2026: SARS UIF page (fetched 2026-12-12): employer 1 % of remuneration, ceiling R17 712 per month (R212 544 a year) from 1 June 2021 (UIC Act s. 6). Check: company payroll 9,876,543, 25 employees -> cap 25 x 212,544 = 5,313,600 -> 1 % = 53,136: "With effect from 1 June 2021 – R 17 712 per month (R 212 544 annually)". Reviewed. -/
theorem anchor_O2_ZaGlobal_uifLegacy_doc : True := trivial
-- provenance: statute (UIC Act s. 6; ceiling R212 544 a year; 25 x 212,544 x 1 % = 53,136)
#guard ((ZaGlobal.uifLegacy.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 9876543, employees := 25 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [53136]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sars_value-added-tax_20261213.txt (sha256 44e1ee286bb066a2, offset 6562), in force: in force 2026: SARS VAT page (fetched 2026-12-12): standard rate 15 % (VAT Act s. 7(1)(a)); the proposed increase was withdrawn (rate maintained at 15 %). Zero-rated and exempt supplies not modelled in vatX (classOf all standard): "VAT is levied at the standard rate of 15% on the supply of goods and services by registered vendors". Reviewed. -/
theorem anchor_O2_ZaGlobal_vatX_doc : True := trivial
-- provenance: statute (VAT Act s. 7(1)(a) 15 %)
#guard ZaGlobal.vatX.standard == 1500
