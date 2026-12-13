import MwGlobal.Consumption
import MwGlobal.Other
import MwGlobal.Y2026.Corp
import MwGlobal.Y2026.Vat

/-!
# MwGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw_taxation_amendment_act36_2025.txt (sha256 cd359324970349b7, offset 6389), in force: Act No. 36 of 2025 s. 6 (a): in Eleventh Schedule para (c)(ii) 'ten billion kwacha' becomes 'five billion kwacha'; para (c)(ii) as substituted by the Taxation (Amendment) Act 2024 s. 7 (a) reads 'an additional tax of ten percent shall be charged on any taxable income above ten billion kwacha' (R4/fetch/mw10/Taxation_Act_Amendments_2024.pdf, sha256 116a8df31a5ecef5); base rate para (c) 'thirty per cent of taxable income' (Taxation (Amendment) Act 2020, R4/fetch/mw10, sha256 2faf8c0d042096eb); read as 30 % up to K5 billion and 40 % above, as the MRA notice of 30.12.2025 states (second anchor); in force from 30.12.2025; 2026-27 Budget Policy Statement paras 118-142 (law/mw_budget_policy_statement_2026_27.txt) read: no change to this provision announced: "under paragraph (c)(ii), by deleting the word “ten”, principal Act immediately after the word “of” and substituting therefor, the word “five”;". Reviewed.b. -/
theorem anchor_MwGlobal_Y2026_Corp_citR26_o3b : MwGlobal.Y2026.Corp.citR26.sched = TaxKernel.Schedule.ofUpper [(5 * 1000000000, 30 * 100)] ((30 + 10) * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw_mra_notice_new_tax_measures_2025_12.txt (sha256 81f0e08e69412278, offset 1138), in force: MRA Public Notice 'New tax measures for mid-year budget review', effective 30.12.2025, item 3 Supernormal Profit Tax (official statement of the Act No. 36 of 2025 s. 6 (a) result): "Taxable incomes below K5 billion will be taxed at 30 percent and those in excess of K5 billion at 40 percent". Reviewed.b. -/
theorem anchor_MwGlobal_Y2026_Corp_citR26_notice_o3b : MwGlobal.Y2026.Corp.citR26.sched = TaxKernel.Schedule.ofUpper [(5 * 1000000000, 30 * 100)] (40 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw_vat_amendment_no2_act37_2025.txt (sha256 063034ca0950926c, offset 25382), in force: Value Added Tax (Amendment) (No. 2) Act 2025 (Act No. 37 of 2025) s. 2, amending s. 9 of the VAT Act Cap. 42:02; in force 30.12.2025 (MRA notice of the same date: 'Increased VAT rate from 16.5% to 17.5%'); 2026-27 Budget Policy Statement paras 118-142 (law/mw_budget_policy_statement_2026_27.txt) read: no change to this provision announced: "The Value Added Tax Act is amended, in section 9, by deleting Amendment the word “16.5” and substituting therefor the word “17.5”.". Reviewed.b. -/
theorem anchor_MwGlobal_Y2026_vatX26_o3b : MwGlobal.Y2026.vatX26.standard = 175 * 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw_stamp_duties_order_gn86_2020.txt (sha256 3a1118f2091c3aef, offset 7718), in force: Stamp Duties Order 2020 (G.N. 86 of 2020) Schedule item 7, conveyance or transfer on sale: K3 for every K100 above K200 = 3 % (OCR: '1<200' = K200, 'KlOO' = K100); not amended by Acts 36/37 of 2025 nor in the 2026-27 Budget Policy Statement, so in force throughout 2026. Model ignores the fixed K5-K50 amounts up to K200 and the round-up of a fractional K100 (not modelled): "Exceeds 1<200, for every KlOO and also for any fractional part of K 100 K3". Reviewed.b. -/
theorem anchor_MwGlobal_stampConveyanceBp_o3b : MwGlobal.stampConveyanceBp = 3 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw_customs_excise_tariffs_order_2022_upd2024_25.txt (sha256 9a9e210ad5dc201d, offset 229048), in force: Customs and Excise (Tariffs) (No. 3) Order 2022 (G.N. 30 of 2022), MRA updated version 2024-2025, Part III excise column (third-last column, before VAT); no change on this line in the Mid-Year Review measures of 30.12.2025 (law/mw_mra_notice_new_tax_measures_2025_12.txt, only cement surcharge) nor in the 2026-27 Budget Policy Statement paras 118-142, so in force throughout 2026: beer 2203.00.90 excise 40 %: "2203.00.90 Other . . .. . . .. .. l 30% 25% 14% 30% Free 15% 40% 16.5% 10%". Reviewed.b. -/
theorem anchor_MwGlobal_accises_beer_o3b : (MwGlobal.accises.map (·.advBp)).take 1 = [40 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw_customs_excise_tariffs_order_2022_upd2024_25.txt (sha256 9a9e210ad5dc201d, offset 229493), in force: Customs and Excise (Tariffs) (No. 3) Order 2022 (G.N. 30 of 2022), MRA updated version 2024-2025, Part III excise column (third-last column, before VAT); no change on this line in the Mid-Year Review measures of 30.12.2025 (law/mw_mra_notice_new_tax_measures_2025_12.txt, only cement surcharge) nor in the 2026-27 Budget Policy Statement paras 118-142, so in force throughout 2026: wine 2204.21.10 excise 95 %: "2204.21.10 --In containers holding 2 l or less . . l 30% 25% 6% 12.5% Free Free 95% 16.5% 10%". Reviewed.b. -/
theorem anchor_MwGlobal_accises_wine_o3b : ((MwGlobal.accises.map (·.advBp)).drop 1).take 1 = [95 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw_customs_excise_tariffs_order_2022_upd2024_25.txt (sha256 9a9e210ad5dc201d, offset 233773), in force: Customs and Excise (Tariffs) (No. 3) Order 2022 (G.N. 30 of 2022), MRA updated version 2024-2025, Part III excise column (third-last column, before VAT); no change on this line in the Mid-Year Review measures of 30.12.2025 (law/mw_mra_notice_new_tax_measures_2025_12.txt, only cement surcharge) nor in the 2026-27 Budget Policy Statement paras 118-142, so in force throughout 2026: spirits 2208.30.90 (and 2208.50.99, same 110 %) excise 110 %: "2208.30.90 --Other . . . . l/laa 30% 25% 9% 30% Free 15% 110% 16.5% 10%". Reviewed.b. -/
theorem anchor_MwGlobal_accises_spirits_o3b : ((MwGlobal.accises.map (·.advBp)).drop 2).take 1 = [110 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw_customs_excise_tariffs_order_2022_upd2024_25.txt (sha256 9a9e210ad5dc201d, offset 228271), in force: Customs and Excise (Tariffs) (No. 3) Order 2022 (G.N. 30 of 2022), MRA updated version 2024-2025, Part III excise column (third-last column, before VAT); no change on this line in the Mid-Year Review measures of 30.12.2025 (law/mw_mra_notice_new_tax_measures_2025_12.txt, only cement surcharge) nor in the 2026-27 Budget Policy Statement paras 118-142, so in force throughout 2026: sweetened waters 2202.10.19 excise 10 %: "2202.10.19 ----Other .. .. .. .. l 30% 25% 14% 15% Free Free 10% 16.5% 10%". Reviewed.b. -/
theorem anchor_MwGlobal_accises_soft_o3b : ((MwGlobal.accises.map (·.advBp)).drop 3).take 1 = [10 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw_customs_excise_tariffs_order_2022_upd2024_25.txt (sha256 9a9e210ad5dc201d, offset 275135), in force: Customs and Excise (Tariffs) (No. 3) Order 2022 (G.N. 30 of 2022), MRA updated version 2024-2025, Part III excise column (third-last column, before VAT); no change on this line in the Mid-Year Review measures of 30.12.2025 (law/mw_mra_notice_new_tax_measures_2025_12.txt, only cement surcharge) nor in the 2026-27 Budget Policy Statement paras 118-142, so in force throughout 2026: motor spirit 2710.12.19 excise 10 %, VAT Exempt; diesel 2710.12.99 the same ('10% Exempt'): "2710.12.19 ----Other motor spirit . .. . kg/litre 10% 10% 2% 10% Free Free 10% Exempt 10%". Reviewed.b. -/
theorem anchor_MwGlobal_accises_fuel_o3b : (MwGlobal.accises.map (·.advBp)).drop 4 = [10 * 100, 10 * 100] ∧ (MwGlobal.accises.map (·.vatBp)).drop 4 = [0, 0] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mw_customs_excise_tariffs_order_2022_upd2024_25.txt (sha256 9a9e210ad5dc201d, offset 229048), in force: Customs and Excise (Tariffs) (No. 3) Order 2022 (G.N. 30 of 2022), MRA updated version 2024-2025, Part III excise column (third-last column, before VAT); no change on this line in the Mid-Year Review measures of 30.12.2025 (law/mw_mra_notice_new_tax_measures_2025_12.txt, only cement surcharge) nor in the 2026-27 Budget Policy Statement paras 118-142, so in force throughout 2026: 2026 list keeps the 2025 excise rates (beer 40, wine 95, spirits 110, sweetened waters 10, motor spirit 10, diesel 10 %); VAT inside price 17.5 % from Act No. 37 of 2025: "2203.00.90 Other . . .. . . .. .. l 30% 25% 14% 30% Free 15% 40% 16.5% 10%". Reviewed.b. -/
theorem anchor_MwGlobal_Y2026_Corp_accises26_o3b : MwGlobal.Y2026.Corp.accises26.map (·.advBp) = [40 * 100, 95 * 100, 110 * 100, 10 * 100, 10 * 100, 10 * 100] := by decide
