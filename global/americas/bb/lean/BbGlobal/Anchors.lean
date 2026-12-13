import BbGlobal.Consumption
import BbGlobal.Corporate
import BbGlobal.CxeConcepts
import BbGlobal.Y2026.Model
import BbGlobal.Y2026.Pit.Basic
import BbGlobal.Y2026.Social
import BbGlobal.Y2Property16
import BbGlobal.Y2Wages5

/-!
# BbGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nis_earnings_ceiling_2026_20261211.txt (sha256 92dfa020c41cdbc7, offset 3902), in force: National Insurance and Social Security Service (nis.gov.bb) notice: maximum insurable earnings $5,360 a month from 1 January 2026, contribution rates unchanged; the anchor proves the ceiling only (the 12.75 % employer rate is not printed in the saved texts): "Effective January 1, 2026 The National Insurance and Social Security Service wishes to advise employers, employees, and self-employed persons of upcoming increases to the Insurable Earnings Ceiling. Effective January 1, 2026, the maximum insurable earnings ceiling will be as follows: $5,360 for monthly paid workers". Reviewed. -/
theorem anchor_BbGlobal_Y2026_Social_nis26 : BbGlobal.Y2026.Social.nis26.ceiling = 5360 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nis_rrf_2025_20261211.txt (sha256 d428a783c8e667c2, offset 4063), in force: NISSS notice Implementation of Resilience and Regeneration Fund (25.4.2025): employer 0.25 % from 1 April 2025, no ceiling: "For employers, a new contribution rate of 0.25% has been introduced.". Reviewed. -/
theorem anchor_BbGlobal_Y2026_Social_rrf26 : BbGlobal.Y2026.Social.rrf26.sched = TaxKernel.Schedule.flat 25 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_2024-15.txt (sha256 128f662d254afb8c, offset 22528), in force: Income Tax (Amendment and Validation) Act, 2024-15 (Barbados Revenue Authority PDF, law/ita_2024-15.txt saved earlier, not compared): new s. 43 (8): corporation tax 9 % from income year 2024 (the 5.5 % small-business and shipping rates of s. 43 (9) are not modelled here): "“(8) With effect from income year 2024, commencing 1st January, 2024, the tax payable by a company upon its taxable income shall be 9 per cent.". Reviewed. -/
theorem anchor_BbGlobal_Corporate_regime_a21 : BbGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat (9 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat_2011-10.txt (sha256 4b3aa8dc8b69f236, offset 1509), in force: Value Added Tax (Amendment) Act 2011-10, new s. 6 (2) of the VAT Act Cap. 87: 17.5 %; no later change of the standard rate found in the saved BRA texts nor in the 2026 BRA policy notes (bra_pn_*), so in force throughout 2026 (OCR 'ofthe' = 'of the'): "is equal to 17.5 per cent ofthe value of the supply". Reviewed.b. -/
theorem anchor_BbGlobal_Consumption_vat_o3b : BbGlobal.Consumption.vat.standard = 175 * 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_2018-54.txt (sha256 9630a025bd2ed468, offset 6850), in force: Income Tax (Amendment) (No. 3) Act 2018-54 s. 12 (b), amending s. 65 (4) of the Income Tax Act Cap. 73 (dividends to a non-resident): 5 %; not changed by Act 2024-15 (saved), so in force throughout 2026: "in subsection (4) by deleting the words "15 per cent" appearing in the second line thereof and substituting the words "5 per cent"". Reviewed.b. -/
theorem anchor_BbGlobal_Corporate_wht_dividend_o3b : (BbGlobal.Corporate.wht.rules.map (·.rateBp)).take 1 = [5 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_2024-15.txt (sha256 128f662d254afb8c, offset 24904), in force: Income Tax (Amendment and Validation) Act 2024-15, s. 43B (4.5 % on qualifying IP income on election) against s. 43 (8) 9 % ('with effect from income year 2024 ... shall be 9 per cent', same Act): the model leaves 1 - 4.5/9 = 50 % of the qualifying income out of the 9 % base; in force from income year 2024, so throughout 2026: "calculated in accordance with section 22A, may be 4.5 per cent, subject to an election made by the company". Reviewed.b. -/
theorem anchor_BbGlobal_CxeConcepts_params26_ip_o3b : BbGlobal.CxeConcepts.params26.ip.map (·.tiers) = some [((-1), 10000 - 10000 * 45 / 90)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bra_pn_pit_rates_2026.txt (sha256 236247e4d3a98261, offset 2523), in force: BRA Policy Note 'Reduction in Personal Income Tax Rates' (April 2026), Income Tax Act Cap. 73 s. 42 rates for income year 2026: 11.5 % on income above the $25,000 allowance up to $75,000 (i.e. the first $50,000 of taxable income) and 27.5 % above; in force for income year 2026: "Taxable Income: $75,000.00 Tax on first $50,000 = ($50,000 x 11.5%) = $5,750 Tax on the remainder ($25,000* $27.5%) =$6,875". Reviewed.b. -/
theorem anchor_BbTax26_sched_o3b : BbTax26.sched = TaxKernel.Schedule.ofList [(0, 115 * 10), (75000 - 25000, 275 * 10)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nis_contribution_rates_20261213.txt (sha256 48e2be6508d62675, offset 7431), in force: National Insurance and Social Security Service, Contribution Rates & Earnings Ceilings page (https://www.nis.gov.bb/contribution-rates/, fetched 13.12.2026, rates '2018 to Present'; ceiling table row 2026); National Insurance and Social Security Act Cap. 47; in force throughout 2026: employee total 11.00 % below the ceiling (monthly BBD 4,000: 11 % x 4,000 + RRF 0.25 % x 4,000, in ten-thousandths of BBD): "Private Sector Employees – “R” Funds and Levies Employee % Employer % Total% National Insurance 6.75 6.75 13.50 Non-Contributory 2.00 2.00 4.00 Unemployment 0.75 0.75 1.50 Employment Injury 0.00 0.75 0.75 Severance 0.00 0.50 0.50 Training Levy 0.50 0.50 1.00 Health Service Contribution 1.00 1.50 2.50 Total 11.00". Reviewed.b. -/
theorem anchor_BbTax26_nisMonthCents_rate_o3b : BbTax26.nisMonthCents 0 4000 = 1100 * 4000 + 25 * 4000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nis_contribution_rates_20261213.txt (sha256 48e2be6508d62675, offset 10496), in force: National Insurance and Social Security Service, Contribution Rates & Earnings Ceilings page (https://www.nis.gov.bb/contribution-rates/, fetched 13.12.2026, rates '2018 to Present'; ceiling table row 2026); National Insurance and Social Security Act Cap. 47; in force throughout 2026: monthly insurable earnings ceiling 5,360 for 2026 (monthly BBD 8,000: 11 % x 5,360 + RRF 0.25 % x 8,000 on gross, no ceiling for the RRF per the NISSS RRF notice law/nis_rrf_2025_20261211.txt): "2025 1219.00 5280.00 2026 1238.00 5360.00". Reviewed.b. -/
theorem anchor_BbTax26_nisMonthCents_ceiling_o3b : BbTax26.nisMonthCents 0 8000 = 1100 * 5360 + 25 * 8000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nis_contribution_rates_20261213.txt (sha256 48e2be6508d62675, offset 8565), in force: National Insurance and Social Security Service, Contribution Rates & Earnings Ceilings page (https://www.nis.gov.bb/contribution-rates/, fetched 13.12.2026, rates '2018 to Present'; ceiling table row 2026); National Insurance and Social Security Act Cap. 47; in force throughout 2026: self-employed total 17.00 %; second levy RRF 0.25 % = 1/400: "Self-employed – “S” Funds and Levies 2018 to Present National Insurance 13.50 Non-Contributory 2.00 Training Levy 0.50 Health Service Contribution 1.00 Total 17.00". Reviewed.b. -/
theorem anchor_BbGlobal_Y2Wages5_levies26_rate_o3b : (BbGlobal.Y2Wages5.levies26.map fun l => l.rules.map fun r => (r.rateNum, r.rateDen)) = [[(17, 100)], [(1, 400)]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/nis_contribution_rates_20261213.txt (sha256 48e2be6508d62675, offset 10496), in force: National Insurance and Social Security Service, Contribution Rates & Earnings Ceilings page (https://www.nis.gov.bb/contribution-rates/, fetched 13.12.2026, rates '2018 to Present'; ceiling table row 2026); National Insurance and Social Security Act Cap. 47; in force throughout 2026: monthly ceiling 5,360 for 2026 x 12 = annual cap; RRF without ceiling: "2025 1219.00 5280.00 2026 1238.00 5360.00". Reviewed.b. -/
theorem anchor_BbGlobal_Y2Wages5_levies26_cap_o3b : (BbGlobal.Y2Wages5.levies26.map fun l => l.rules.map (·.cap)) = [[5360 * 12], [-1]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bra_pn_cic_2026.txt (sha256 8beec7f33cb642ef, offset 1655), in force: BRA Policy Note OGC No. 002/2026 'Compensatory Income Credit' (April 2026), Income Tax Act Cap. 73 s. 65G, income year 2026: band $25,001 to $50,000: "Individuals who earn $25,001 up to a maximum of $50,000 annually will be entitled to the CIC.". Reviewed.b. -/
theorem anchor_BbTax26_cicBand_o3b : BbTax26.cicLow = 25001 - 1 ∧ BbTax26.cicHigh = 50000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bra_pn_cic_2026.txt (sha256 8beec7f33cb642ef, offset 1265), in force: BRA Policy Note OGC No. 002/2026, s. 65G, income year 2026: maximum credit $2,875.00: "with effect from income year 2026, the CIC credit will be a maximum of $2,875.00.". Reviewed.b. -/
theorem anchor_BbTax26_cicMax_o3b : BbTax26.cicMax = 2875 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita_2020-10.txt (sha256 ee637badbeb7d0d9, offset 4083), in force: Income Tax (Amendment) Act 2020-10 s. 9 (a), amending s. 65 (4A) of the Income Tax Act Cap. 73 (dividends of a resident company to a resident individual): 15 %; not changed by Act 2024-15 (saved) nor by the 2026 BRA policy notes, so in force throughout 2026 (123,457 x 15 % = 18,518.55, rounded down to 18,518): "in subsection (4A) by deleting the words “12.5 per cent” and substituting the words “15 per cent”". Reviewed.b. -/
theorem anchor_BbGlobal_Y2026_dividendWithholding_o3b : BbGlobal.Y2026.dividendWithholding 123457 = 123457 * 15 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cap84a_sec006_mirror.md (sha256 9b4b3c0b07af4f0d, offset 2618), in force: Property Transfer Tax Act Cap. 84A s. 5(1) (2.5 per cent) and s. 6(1A.1)(b) (land with a building: tax on the consideration exceeding $150 000), barbados-law mirror commit 0031042b; no 2025-2026 amendment found, in force 2026. 1/40 = 2.5 %: "exceeds $150 000, tax is payable on the amount by which the value or the amount of the consideration exceeds $150 000". Reviewed.b. -/
theorem anchor_BbGlobal_Y2Property16_transfers26_ptt_o3b : ((BbGlobal.Y2Property16.transfers26.map fun t => (t.rate.bands.map (fun b => (b.upTo, b.rateNum)), t.rate.rateDen))).take 2 = [([(150000, 0), (-1, 1)], 40), ([(-1, 1)], 40)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cap91_schedule01_mirror.md (sha256 03e3243c53007b89, offset 4916), in force: Stamp Duty Act Cap. 91 First Schedule, CONVEYANCE or transfer on sale: $10 for every $1000 or part thereof (= 1/100); the round-up of a part of $1000 is not modelled (max error $10); barbados-law mirror commit 0031042b, in force 2026: "For every $1000 or part thereof ........................................................... $ 10.00". Reviewed.b. -/
theorem anchor_BbGlobal_Y2Property16_transfers26_stamp_o3b : ((BbGlobal.Y2Property16.transfers26.map fun t => (t.rate.bands.map (fun b => (b.upTo, b.rateNum)), t.rate.rateDen))).drop 2 = [([(-1, 1)], 100)] := by decide
