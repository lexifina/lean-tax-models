import ZmGlobal.Capital
import ZmGlobal.Consumption
import ZmGlobal.Corporate
import ZmGlobal.Customs
import ZmGlobal.Other
import ZmGlobal.Property
import ZmGlobal.Social
import ZmGlobal.Y2026.Consumption
import ZmGlobal.Y2026.Pit

/-!
# ZmGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_ita17_2025.pdf.txt (sha256 786ed0b71d6ad9d7, offset 10376), in force: Income Tax (Amendment) (No. 2) Act No. 17 of 2025 s. 17 (a), Charging Schedule para 5 (e), in operation 1 January 2026 (official Parliament PDF via an archived copy; amounts in words: no text_values): "(i) zero percent per annum on turnover that does not exceed thirty thousand Kwacha; (ii) four percent per annum on turnover between thirty thousand Kwacha and eight hundred thousand Kwacha; or (iii) sixteen percent per annum on turnover that exceeds eight hundred thousand Kwacha". Reviewed. -/
theorem anchor_ZmGlobal_Y2026_Pit_rentalSched26 : ZmGlobal.Y2026.Pit.rentalSched26 = TaxKernel.Schedule.ofList [(0, 0), (30000, 400), (800000, 1600)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_cea18_2025.pdf.txt (sha256 554e0c24523fa2af, offset 16690), in force: Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025 s. 12, Appendix II (b), (d), in operation 1.1.2026: plastic carrier bags 30 -> 100 %, new headings 16 (arms) and 17 (cartridges) 30 %: "(b) in heading 12, in the Duty Rate Column opposite subheadings 3923.21.91 and 3923.29.91, by the deletion of the figure “30%” and the substitution therefor of the figure “100%”; (c) in heading 14— (i) by the deletion of subheadings 8703.40.90, 8703.50.90, 8703.60.90 and 8703.70.90; and (ii) by the insertion of the following new subheadings immediately after subheading 8703.33.90: Heading Descript". Reviewed. -/
theorem anchor_ZmGlobal_Y2026_zmSubExcises26 : (ZmGlobal.Y2026.zmSubExcises26.map (·.adValoremBp)) = [100 * 100, 100 * 100, 30 * 100, 30 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_cea18_2025.pdf.txt (sha256 554e0c24523fa2af, offset 16529), in force: Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025 Appendix II (a), from 1.1.2026: clear beer 2203.00.90 40 % (wine and spirits: separate anchor on Act No. 11 of 2025): "(a) in heading 4, in the Duty Rate Column opposite subheading 2203.00.90, by the deletion of the figure “50%” and the substitution therefor of the figure “40%”;". Reviewed. -/
theorem anchor_ZmGlobal_Y2026_accises26 : ((ZmGlobal.Y2026.accises26.head?).map (·.advBp)) = some (40 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_cea11_2025.pdf.txt (sha256 249f40b61670e1af, offset 4991), in force: Customs and Excise (Amendment) Act No. 11 of 2025 Appendix (d), (e), from 19.8.2025, not amended by Act No. 18 of 2025: wine 22.04 and spirits Ex.22.08 80 %: "(d) heading 5, in the Duty Rate Column opposite headings 22.04 and 22.05, by the deletion of the figure “60%” and the substitution therefor of the figure “80%”; (e) heading 6, in the Duty Rate Column opposite subheadings 2207.10.00, 2207.20.10, 2207.20.90 and Ex.22.08, by the deletion of the figure “60%” and the substitution therefor of the figure “80%”". Reviewed. -/
theorem anchor_ZmGlobal_Y2026_accises26_wine_spirits : (((ZmGlobal.Y2026.accises26.drop 1).take 2).map (·.advBp)) = [80 * 100, 80 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_ita17_2025.pdf.txt (sha256 786ed0b71d6ad9d7, offset 9014), in force: Income Tax (Amendment) (No. 2) Act No. 17 of 2025, in operation 1 Jan 2026 (parliament.gov.zm PDF, an archived copy 2026-08-13): s. 16 (a), Ninth Schedule Part I as substituted (36-49 seater K10,368 .. below 12 seater K1,296 per vehicle per annum): "PART I TAX ON PUBLIC SERVICE VEHICLES FOR THE CARRIAGE OF PERSONS Type of vehicle (seating Amount of tax per capacity) ` vehicle (per annum) 36 – 49 seater K10,368.00 22 – 35 seater K7,776.00 18 – 21 seater K5,184.00 12 – 17 seater K2,592.00 Below 12 seater (including taxis) K1,296.00". Reviewed. -/
theorem anchor_ZmGlobal_psvTaxAmount_2026 : ZmGlobal.psvTaxAmount true 11 = 1296 ∧ ZmGlobal.psvTaxAmount true 12 = 2592 ∧ ZmGlobal.psvTaxAmount true 17 = 2592 ∧ ZmGlobal.psvTaxAmount true 18 = 5184 ∧ ZmGlobal.psvTaxAmount true 21 = 5184 ∧ ZmGlobal.psvTaxAmount true 22 = 7776 ∧ ZmGlobal.psvTaxAmount true 35 = 7776 ∧ ZmGlobal.psvTaxAmount true 36 = 10368 ∧ ZmGlobal.psvTaxAmount true 49 = 10368 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_ita17_2025.pdf.txt (sha256 786ed0b71d6ad9d7, offset 4078), in force: Income Tax (Amendment) (No. 2) Act No. 17 of 2025, in operation 1 Jan 2026 (parliament.gov.zm PDF, an archived copy 2026-08-13): s. 7 (a), s. 64A (1A) (no Part I tax from fifty seats): "(1A) Subsection (1) shall not apply to income earned from a public service vehicle for the carriage of persons with a seating capacity of fifty seats and above.". Reviewed. -/
theorem anchor_ZmGlobal_psvTaxAmount_2026_1A : ZmGlobal.psvTaxAmount true 50 = 0 ∧ ZmGlobal.psvTaxAmount true 64 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_ita17_2025.pdf.txt (sha256 786ed0b71d6ad9d7, offset 10256), in force: Income Tax (Amendment) (No. 2) Act No. 17 of 2025, in operation 1 Jan 2026 (parliament.gov.zm PDF, an archived copy 2026-08-13): s. 17 (a), Charging Schedule para 5 (e) as substituted (0 % to K30,000, 4 % to K800,000, 16 % above): "(e) the maximum rate of tax for the turnover received by a person or partnership from the letting of property shall be— (i) zero percent per annum on turnover that does not exceed thirty thousand Kwacha; (ii) four percent per annum on turnover between thirty thousand Kwacha and eight hundred thousand Kwacha; or (iii) sixteen percent per annum on turnover that exceeds eight hundred thousand Kwacha". Reviewed. -/
theorem anchor_ZmGlobal_coRentalSched26 : ZmGlobal.coRentalSched26 = TaxKernel.Schedule.ofList [(0, 0 * 100), (30000, 4 * 100), (800000, 16 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_ita17_2025.pdf.txt (sha256 786ed0b71d6ad9d7, offset 1946), in force: Income Tax (Amendment) (No. 2) Act No. 17 of 2025, in operation 1 Jan 2026 (parliament.gov.zm PDF, an archived copy 2026-08-13): s. 30 (1A) as inserted (railway SPV losses deducted from 70 % of income): "(1A) Despite subsection (1), a loss incurred by a special purpose vehicle in the railway sector in a charge year from a source shall be deducted from seventy percent of the income". Reviewed. -/
theorem anchor_ZmGlobal_citRailwayPpp26_loss : (ZmGlobal.citRailwayPpp26 0 "").lossExcessBp = 70 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_ita17_2025.pdf.txt (sha256 786ed0b71d6ad9d7, offset 1117), in force: Income Tax (Amendment) (No. 2) Act No. 17 of 2025, in operation 1 Jan 2026 (parliament.gov.zm PDF, an archived copy 2026-08-13): s. 29 (1B) as inserted (railway SPV interest cap 70 % of tax EBITDA): "in ascertaining business gains or profits of a special purpose vehicle in the railway sector in a charge year, a deduction shall not be allowed on gross interest expense that exceeds seventy percent of the tax earnings before interest". Reviewed. -/
theorem anchor_ZmGlobal_citRailwayPpp26_interest : (ZmGlobal.citRailwayPpp26 0 "").interestCapBp = 70 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_ita17_2025.pdf.txt (sha256 786ed0b71d6ad9d7, offset 9546), in force: Income Tax (Amendment) (No. 2) Act No. 17 of 2025 s. 16 (c), Ninth Schedule Part III as substituted, in operation 1 Jan 2026 (lottery and betting brick and mortar 15 %, online items removed); the 2025 online rates in the other branch are 2025 model values: "PART III TAX ON BETTING AND GAMING Type of Game Monthly Tax Rate or Monthly tax Amount 1. Casino Games (Brick and Mortar) K5,000 per table 2. Lottery Winning (Brick and 15 percent of net Mortar) proceeds 3. Betting (Brick and Mortar) 15 percent of gross takings". Reviewed. -/
theorem anchor_ZmGlobal_gamblingOpSpec : (ZmGlobal.gamblingOpSpec true "lottery" "").map (·.1) = some (15 * 100) ∧ (ZmGlobal.gamblingOpSpec true "betting" "").map (·.1) = some (15 * 100) ∧ (ZmGlobal.gamblingOpSpec true "betting" "online").map (·.1) = none ∧ (ZmGlobal.gamblingOpSpec true "lottery" "online").map (·.1) = none := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_cea18_2025.pdf.txt (sha256 554e0c24523fa2af, offset 9250), in force: Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025, in operation 1 Jan 2026 (parliament.gov.zm PDF): s. 11, App. I (a), (b) (i)-(ii), (d), (e) (i)-(ii), (f) (i)-(ii), (g): First Schedule meat and dairy 40 %, polyester, float glass and steel 25 %, 8419.89.00 free: "(a) Chapter 2, in the Customs Duty Rate column opposite subheadings— 0204.10.00, 0204.21.00, 0204.22.00, 0204.23.00, 0204.30.00, 0204.41.00, 0204.43.00, 0204.50.00, 0205.00.00, 0206.80.10, 0206.80.90, 0206.90.10, 0206.90.90, 0207.24.00, 0207.25.00, 0207.26.00, 0207.27.00, 0207.41.00, 0207.42.00, 0207.43.00, 0207.44.00, 0207.45.00, 0207.51.00, 0207.52.00, 0207.53.00, 0207.54.00, 0207.55.00, 0207.60". Reviewed. -/
theorem anchor_ZmGlobal_statFirstSchedLines : (ZmGlobal.statFirstSchedLines true).map (·.adValoremBp) = List.replicate 67 (40 * 100) ++ List.replicate 14 (25 * 100) ++ [0] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_cea18_2025.pdf.txt (sha256 554e0c24523fa2af, offset 38826), in force: Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025, in operation 1 Jan 2026 (parliament.gov.zm PDF): s. 14, App. IV (a) (i) 5 % -> 10 %, (a) (ii) 5 % -> 20 %, (a) (iii) 10 % -> 20 %, (c) 0402.29.40 and 5503.20.00 inserted at 10 % (the unchanged 5 / 10 / 30 % rows are not in this text): "Part I of the Fourth Schedule to the principal Act is amended— (a) in the surtax column opposite subheadings — (i) 0202.10.00, 0202.20.00, 0204.10.00, 0204.21.00, 0204.22.00, 0204.30.00, 0204.41.00, 0204.50.00, 0205.00.00, 0206.10.00, 0206.21.00, 0206.22.00, 0206.29.00, 0206.30.00, 0206.41.00, 0206.49.00, 0206.80.10, 0206.80.90, 0206.90.10, 0206.90.90, 0208.10.00, 0208.30.00, 0208.90.00, 0209.10.0". Reviewed. -/
theorem anchor_ZmGlobal_statSurcharges : ((ZmGlobal.statSurcharges true).map (·.adValoremBp)).getD 0 0 = 10 * 100 ∧ ((ZmGlobal.statSurcharges true).map (·.adValoremBp)).getD 3 0 = 20 * 100 ∧ ((ZmGlobal.statSurcharges true).map (·.adValoremBp)).getD 4 0 = 20 * 100 ∧ ((ZmGlobal.statSurcharges true).map (·.adValoremBp)).getD 6 0 = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_cea18_2025.pdf.txt (sha256 554e0c24523fa2af, offset 16869), in force: Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025, in operation 1 Jan 2026 (parliament.gov.zm PDF): s. 12, App. II (c), Second Schedule heading 14 (2) new hybrid subheadings 8703.40.19-8703.70.39 at 15 %: "(c) in heading 14— (i) by the deletion of subheadings 8703.40.90, 8703.50.90, 8703.60.90 and 8703.70.90; and (ii) by the insertion of the following new subheadings immediately after subheading 8703.33.90: Heading Description of Goods Harmonised Statistical Duty Rate Commodity Unit Duty Description Rate and Coding System Heading 14. (2) Motor Cars and 8703.40.19 No. 15%". Reviewed. -/
theorem anchor_ZmGlobal_vehicleExciseTaxes26 : ((ZmGlobal.vehicleExciseTaxes26.drop 4).head?).map (fun v => v.parts.map (fun p => (p.2.steps, p.2.den))) = some [([(0, 15 * 100)], 10000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_mrc_act14_2024.txt (sha256 565b0c41c30ce2a2, offset 99438), in force: Minerals Regulation Commission Act No. 14 of 2024 s. 68 (1)-(3), in force 2026 (Act No. 40 of 2026 amends only the Board). Conditions: mineral class: input; norm/gross value base: modelled; incremental copper bands: modelled; advance payment s. 68 (4): not modelled.: "the mineral royalty payable is at the rate of eight percent of the norm value of the cobalt or vanadium". Reviewed. -/
-- provenance: statute (Act No. 14 of 2024 s. 68 (1) (a) 'five percent' base, (b) 'five percent' energy/industrial, (c) 'six percent' gemstones, (d) 'six percent' precious, (3) 'eight percent' cobalt or vanadium)
theorem anchor_ZmGlobal_mineralRateBp_o6 : ZmGlobal.mineralRateBp .cobaltVanadium = 800 ∧ ZmGlobal.mineralRateBp .baseOther = 500 ∧ ZmGlobal.mineralRateBp .energyIndustrial = 500 ∧ ZmGlobal.mineralRateBp .gemstone = 600 ∧ ZmGlobal.mineralRateBp .precious = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_mrc_act14_2024.txt (sha256 565b0c41c30ce2a2, offset 99223), in force: Minerals Regulation Commission Act No. 14 of 2024 s. 68 (1)-(3), in force 2026 (Act No. 40 of 2026 amends only the Board). Conditions: mineral class: input; norm/gross value base: modelled; incremental copper bands: modelled; advance payment s. 68 (4): not modelled.: "(d) ten percent of the norm value when the norm price of copper is seven thousand United States dollars or higher per tonne". Reviewed. -/
-- provenance: statute (Act No. 14 of 2024 s. 68 (2) (a) 'four percent' < US$4 000, (b) 'six point five percent' 4 000-5 000, (c) eight point five percent 5 000-7 000, (d) 'ten percent' >= 7 000; hand values: 3500 x 400 = 1 400 000; 8000: 4000x400 + 1000x650 + 2000x850 + 1000x1000 = 1 600 000 + 650 000 + 1 700 000 + 1 000 000 = 4 950 000)
theorem anchor_ZmGlobal_copperRoyaltyBpNum_o6 : ZmGlobal.copperRoyaltyBpNum 3500 = 1400000 ∧ ZmGlobal.copperRoyaltyBpNum 8000 = 4950000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_ptt_amend_27_2024.pdf.txt (sha256 4f8fdc2dd8d4f399, offset 2006), in force: Property Transfer Tax Act Cap. 340 s. 5 (1) (d)-(e) as substituted by Act No. 27 of 2024 s. 3 (in operation 1 Jan 2025), rate unchanged for 2026 by Act No. 21 of 2025. Conditions: land and unlisted shares: modelled; mining rights 10/8 % and IP 8 %: not modelled; exemptions: input flags.: "(d) eight percent of the realised value in respect of land; (e) eight percent of the realised value in respect of shares". Reviewed. -/
-- provenance: statute (Cap. 340 s. 5 as amended by Act No. 27 of 2024: 'eight percent of the realised value' = 800 bp; pttFor uses pttRateBp)
theorem anchor_ZmGlobal_pttFor_o6 : ZmGlobal.pttRateBp = 800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_ptt_amend_27_2024.pdf.txt (sha256 4f8fdc2dd8d4f399, offset 2006), in force: Property Transfer Tax Act Cap. 340 s. 5 (1) (d)-(e) as substituted by Act No. 27 of 2024 s. 3 (in operation 1 Jan 2025), rate unchanged for 2026 by Act No. 21 of 2025. Conditions: land and unlisted shares: modelled; mining rights 10/8 % and IP 8 %: not modelled; exemptions: input flags.: "(d) eight percent of the realised value in respect of land; (e) eight percent of the realised value in respect of shares". Reviewed. -/
-- provenance: statute (Cap. 340 s. 5 as amended by Act No. 27 of 2024: 'eight percent of the realised value' = 800 bp; pttShareLevies uses pttRateBp)
theorem anchor_ZmGlobal_pttShareLevies_o6 : ZmGlobal.pttRateBp = 800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_ptt_amend_27_2024.pdf.txt (sha256 4f8fdc2dd8d4f399, offset 2006), in force: Property Transfer Tax Act Cap. 340 s. 5 (1) (d)-(e) as substituted by Act No. 27 of 2024 s. 3 (in operation 1 Jan 2025), rate unchanged for 2026 by Act No. 21 of 2025. Conditions: land and unlisted shares: modelled; mining rights 10/8 % and IP 8 %: not modelled; exemptions: input flags.: "(d) eight percent of the realised value in respect of land; (e) eight percent of the realised value in respect of shares". Reviewed. -/
-- provenance: statute (Cap. 340 s. 5 as amended by Act No. 27 of 2024: 'eight percent of the realised value' = 800 bp; pttPropertyTransfers uses pttRateBp)
theorem anchor_ZmGlobal_pttPropertyTransfers_o6 : ZmGlobal.pttRateBp = 800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_ptt_amend_27_2024.pdf.txt (sha256 4f8fdc2dd8d4f399, offset 2006), in force: Property Transfer Tax Act Cap. 340 s. 5 (1) (d)-(e) as substituted by Act No. 27 of 2024 s. 3 (in operation 1 Jan 2025), rate unchanged for 2026 by Act No. 21 of 2025. Conditions: land and unlisted shares: modelled; mining rights 10/8 % and IP 8 %: not modelled; exemptions: input flags.: "(d) eight percent of the realised value in respect of land; (e) eight percent of the realised value in respect of shares". Reviewed. -/
-- provenance: statute (Cap. 340 s. 5 as amended by Act No. 27 of 2024: 'eight percent of the realised value' = 800 bp; pttGratuitousCharges uses pttRateBp)
theorem anchor_ZmGlobal_pttGratuitousCharges_o6 : ZmGlobal.pttRateBp = 800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_ipl_amend47_2021.txt (sha256 d89dbc7bdcef49b4, offset 638), in force: Insurance Premium Levy Act No. 21 of 2015 s. 4 (1) as amended by Act No. 47 of 2021 (five percent levy), in force 2026 (Act No. 28 of 2024 concerns e-invoicing only). Conditions: premium inclusive/net: modelled; reinsurance exclusion: not modelled.: "the words “three percent levy” and the substitution therefor of". Reviewed. -/
-- provenance: statute (Act No. 47 of 2021 s. 2: 'five percent levy' = 500 bp; insuranceLevyCharges uses insuranceLevyBp)
theorem anchor_ZmGlobal_insuranceLevyCharges_o6 : ZmGlobal.insuranceLevyBp = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_ipl_amend47_2021.txt (sha256 d89dbc7bdcef49b4, offset 638), in force: Insurance Premium Levy Act No. 21 of 2015 s. 4 (1) as amended by Act No. 47 of 2021 (five percent levy), in force 2026 (Act No. 28 of 2024 concerns e-invoicing only). Conditions: premium inclusive/net: modelled; reinsurance exclusion: not modelled.: "the words “three percent levy” and the substitution therefor of". Reviewed. -/
-- provenance: statute (Act No. 47 of 2021 s. 2: 'five percent levy' = 500 bp; insuranceDocLevies uses insuranceLevyBp)
theorem anchor_ZmGlobal_insuranceDocLevies_o6 : ZmGlobal.insuranceLevyBp = 500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_sdl46_2016.txt (sha256 6e1416acbb811f9c, offset 3395), in force: Skills Development Levy Act No. 46 of 2016 s. 4 (1) and s. 6 (1) (b), in force 2026 (Acts 13/2017 and 24/2020 change s. 6 (1) (c) and s. 4 (3) only). Conditions: 0.5 % of gross emoluments: modelled; turnover below K800 000 exempt: modelled (input turnover); public service, PBO exemptions: input flags.: "(b) an employer whose annual turnover is below eight hundred thousand kwacha". Reviewed. -/
-- provenance: statute (Act No. 46 of 2016 s. 4 (1) 'at the rate of 0.5 percent' = 50 bp; s. 6 (1) (b) 'below eight hundred thousand kwacha' = 800000)
theorem anchor_ZmGlobal_sdl_o6 : ZmGlobal.sdlRateBp = 50 ∧ ZmGlobal.sdlTurnoverLimit = 800000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_sdl46_2016.txt (sha256 6e1416acbb811f9c, offset 3395), in force: Skills Development Levy Act No. 46 of 2016 s. 4 (1) and s. 6 (1) (b), in force 2026 (Acts 13/2017 and 24/2020 change s. 6 (1) (c) and s. 4 (3) only). Conditions: 0.5 % of gross emoluments: modelled; turnover below K800 000 exempt: modelled (input turnover); public service, PBO exemptions: input flags.: "(b) an employer whose annual turnover is below eight hundred thousand kwacha". Reviewed. -/
-- provenance: statute (Act No. 46 of 2016 s. 4 (1) 'at the rate of 0.5 percent' = 50 bp; s. 6 (1) (b) 'below eight hundred thousand kwacha' = 800000)
theorem anchor_ZmGlobal_sdlExemptTurnover_o6 : ZmGlobal.sdlRateBp = 50 ∧ ZmGlobal.sdlTurnoverLimit = 800000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_sdl46_2016.txt (sha256 6e1416acbb811f9c, offset 3395), in force: Skills Development Levy Act No. 46 of 2016 s. 4 (1) and s. 6 (1) (b), in force 2026 (Acts 13/2017 and 24/2020 change s. 6 (1) (c) and s. 4 (3) only). Conditions: 0.5 % of gross emoluments: modelled; turnover below K800 000 exempt: modelled (input turnover); public service, PBO exemptions: input flags.: "(b) an employer whose annual turnover is below eight hundred thousand kwacha". Reviewed. -/
-- provenance: statute (Act No. 46 of 2016 s. 4 (1) 'at the rate of 0.5 percent' = 50 bp; s. 6 (1) (b) 'below eight hundred thousand kwacha' = 800000)
theorem anchor_ZmGlobal_sdlAdultExempt_o6 : ZmGlobal.sdlRateBp = 50 ∧ ZmGlobal.sdlTurnoverLimit = 800000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_sdl46_2016.txt (sha256 6e1416acbb811f9c, offset 3395), in force: Skills Development Levy Act No. 46 of 2016 s. 4 (1) and s. 6 (1) (b), in force 2026 (Acts 13/2017 and 24/2020 change s. 6 (1) (c) and s. 4 (3) only). Conditions: 0.5 % of gross emoluments: modelled; turnover below K800 000 exempt: modelled (input turnover); public service, PBO exemptions: input flags.: "(b) an employer whose annual turnover is below eight hundred thousand kwacha". Reviewed. -/
-- provenance: statute (Act No. 46 of 2016 s. 6 (1) (b) 'below eight hundred thousand kwacha' = 800000)
theorem anchor_ZmGlobal_sdlDed_o6 : ZmGlobal.sdlDedTurnoverLimit = 800000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/zm_ita17_2025.pdf.txt (sha256 786ed0b71d6ad9d7, offset 3118), in force: ITA Cap. 323 s. 43D (2) as substituted by Act No. 17 of 2025 s. 5 (in operation 1 Jan 2026). Conditions: full-time employee with a disability count: input; capped at profit: modelled.: "43D (2) The amount of the deduction referred to under subsection (1) shall be two thousand five hundred Kwacha.". Reviewed. -/
-- provenance: statute (Act No. 17 of 2025 s. 5: s. 43D (2) 'two thousand five hundred Kwacha' for 2026)
theorem anchor_ZmGlobal_disabledEmpDed_o6 : ZmGlobal.disabledEmpPerEmp true = 2500 := by decide
