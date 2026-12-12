import AmGlobal.Consumption
import AmGlobal.Y2026.Consumption
import AmGlobal.Y2026.Pit

/-!
# AmGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/am_ho245n_2026_arlis230046.txt (sha256 6f32f421ac84fb91, offset 32322), in force: Law HO-245-N on stamp duty art. 12 (1) 1) as amended by HO-477-N (from 1.1.2026), ARLIS consolidated text (arlis 230046): 1 000 AMD to 1 000 000 a month, 15 000 above: "500 001-ից մինչև 1 000 000 դրամ հաշվարկման բազայի դեպքում | 1000 դրամ | 1 000 001 դրամ և ավելի հաշվարկման բազայի դեպքում | 15000 դրամ". Reviewed. -/
theorem anchor_AmGlobal_Y2026_Pit_stampMonth26 : AmGlobal.Y2026.Pit.stampMonth26 200000 = 1000 ∧ AmGlobal.Y2026.Pit.stampMonth26 1000000 = 1000 ∧ AmGlobal.Y2026.Pit.stampMonth26 1000001 = 15000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/am_ho245n_2026_arlis230046.txt (sha256 6f32f421ac84fb91, offset 32662), in force: Law HO-245-N art. 12 (1) 2) as amended by HO-477-N (from 1.1.2026): 12 000 AMD to 12 000 000 a year, 120 000 above: "Մինչև 2 400 000 դրամ հաշվարկման բազայի դեպքում | 12000 դրամ | 2 400 001-ից մինչև 6 000 000 դրամ հաշվարկման բազայի դեպքում | 12000 դրամ | 6 000 001-ից մինչև 12 000 000 դրամ հաշվարկման բազայի դեպքում | 12000 դրամ | 12 000 001 դրամ և ավելի հաշվարկման բազայի դեպքում | 120 000 դրամ". Reviewed. -/
theorem anchor_AmGlobal_Y2026_Pit_stampSelf26 : AmGlobal.Y2026.Pit.stampSelf26 2400000 = 12000 ∧ AmGlobal.Y2026.Pit.stampSelf26 12000000 = 12000 ∧ AmGlobal.Y2026.Pit.stampSelf26 12000001 = 120000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/am_tc_en_arlis229632.txt (sha256 ecf06b690138be36, offset 229027), in force: Tax Code HO-165-N (English text on arlis.am, document 229632), VAT threshold AMD 115 million (art. 59 (4) 1)), unchanged for 2026: "case of being considered a VAT payer on the ground of exceeding the threshold of the amount of AMD 115 million of sales turnover". Reviewed. -/
theorem anchor_AmGlobal_vatThreshold : AmGlobal.vatThreshold = 115000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/am_tc_en_arlis229632.txt (sha256 ecf06b690138be36, offset 375316), in force: Tax Code of Armenia HO-165-N (English text on arlis.am, document 229632) art. 88 (2): coefficient 1,24 from 1.1.2026: "2. In cases prescribed by part 1 of this Article, the following coefficients for calculation of the excise tax shall be accepted as a basis: from 1 January 2024 from 1 January 2025 from 1 January 2026 excise tax calculation coefficient 1.08 1.16 1.24". Reviewed. -/
theorem anchor_AmGlobal_Y2026_coef2026 : AmGlobal.Y2026.coef2026 = 124 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/am_tc_en_arlis229632.txt (sha256 ecf06b690138be36, offset 373919), in force: Tax Code of Armenia HO-165-N (English text on arlis.am, document 229632) art. 88 (1) rows 6 (beer 150 / l), 7 (wine 165 / l) x coefficient 1,24, row 10 (tobacco products 19 500 per 1 000 from 1.1.2026, not multiplied): "6. 2203 00 beer 1 litre 150 7. 2204 grape wine 1 litre 165 8. 2205 vermouth and other grape wines 1 litre 1100 9. 2206 00 other fermented beverages (apple cider, perry (pear cider), mead), expect for fruit, berry, fruity wines and other wines 1 litre 165 10. 2402 (except for 2402 10 000 01 2402 90 000 01 2402 10 000 02 2402 90 000 02) tobacco products 1000 items 16100 17700 19500". Reviewed. -/
theorem anchor_AmGlobal_Y2026_ratePerLitre26 : (AmGlobal.Y2026.ratePerLitre26 .beer).map (·.1) = some (150 * 124) ∧ (AmGlobal.Y2026.ratePerLitre26 .wine).map (·.1) = some (165 * 124) ∧ (AmGlobal.Y2026.ratePerLitre26 .cigarettes).map (fun x => (x.1, x.2.1)) = some (19500, 1000) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/am_tc_en_arlis229632.txt (sha256 ecf06b690138be36, offset 373049), in force: Tax Code of Armenia HO-165-N (English text on arlis.am, document 229632) art. 88 (1) row 2: alcoholic beverages 4 600 AMD per litre from 1.1.2026 (not multiplied); one litre at 40 %: "2 2208 (except for 2208 90 330 0 2208 90 380 0 2208 90 480 0 2208 20 2208 30 2208 40) alcoholic beverages 1 litre 3800 4200 4600". Reviewed. -/
theorem anchor_AmGlobal_Y2026_spiritsDuty26 : AmGlobal.Y2026.spiritsDuty26 { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } = 4600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/am_tc_en_arlis229632.txt (sha256 ecf06b690138be36, offset 374715), in force: Tax Code of Armenia HO-165-N (English text on arlis.am, document 229632) art. 88 (1) rows 17-18 (petrol 43 600, diesel 14 200 per tonne) x coefficient 1,24: "17. 2710 12 Petrol 1 tonne 43600 18. 2710 19 1-2710 19 6) diesel fuel 1 tonne 14200". Reviewed. -/
theorem anchor_AmGlobal_Y2026_fuel26 : AmGlobal.Y2026.fuel26.map (·.perKgNum) = [43600 * 124, 14200 * 124] := by decide
