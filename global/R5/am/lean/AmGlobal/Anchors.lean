import AmGlobal.Consumption
import AmGlobal.Corporate
import AmGlobal.Property
import AmGlobal.Transfers
import AmGlobal.Vehicles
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

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/am_tc_en_arlis229632.txt (sha256 ecf06b690138be36, offset 559983), in force: art. 125(4): (3.1) 5 % dividends; (2) "ten percent for passive incomes, except for the cases prescribed by points 3.1 and 4" (interest, royalty, rent); (5) "20 percent for other incomes derived from the sources of the Republic of Armenia"; Tax Code of RA (HO-165-N), official English ARLIS consolidated text (arlis 229632) as amended to HO-487-N of 17.12.2025; in force 2026: "(3.1) five percent for dividends;". Reviewed. -/
theorem anchor_AmGlobal_whtNonResident_o8 : AmGlobal.whtNonResident.rules.map (·.rateBp) = [500,1000,1000,1000,2000,2000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/am_tc_en_arlis229632.txt (sha256 ecf06b690138be36, offset 864140), in force: art. 229(1)(3) apartments: bands 10/25/47/75/100/200 million at 0,05/0,1/0,2/0,4/0,6/1 %, 1,5 % above 200 million; at 25 million: 10M x 0,05 % + 15M x 0,1 % = 5 000 + 15 000 = 20 000 ("AMD 20 000 plus"); Tax Code of RA (HO-165-N), official English ARLIS consolidated text (arlis 229632) as amended to HO-487-N of 17.12.2025; in force 2026: "AMD 1 326 000 plus 1.5 percent of the part exceeding AMD 200 million of the tax base". Reviewed. -/
theorem anchor_AmGlobal_apartmentBands_o8 : AmGlobal.apartmentBands = [(10000000,5),(25000000,10),(47000000,20),(75000000,40),(100000000,60),(200000000,100)] ∧ AmGlobal.bandTax AmGlobal.apartmentBands 25000000 = 20000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/am_tc_en_arlis229632.txt (sha256 ecf06b690138be36, offset 865211), in force: art. 229(1)(4) residential houses: bands 7/23/50/85/120/200 million at 0,05/0,1/0,2/0,4/0,6/1 %, 1,5 % above; at 23 million: 7M x 0,05 % + 16M x 0,1 % = 3 500 + 16 000 = 19 500; Tax Code of RA (HO-165-N), official English ARLIS consolidated text (arlis 229632) as amended to HO-487-N of 17.12.2025; in force 2026: "AMD 1 223 500 plus 1.5 percent of the part exceeding AMD 200 million of the tax base". Reviewed. -/
theorem anchor_AmGlobal_houseBands_o8 : AmGlobal.houseBands = [(7000000,5),(23000000,10),(50000000,20),(85000000,40),(120000000,60),(200000000,100)] ∧ AmGlobal.bandTax AmGlobal.houseBands 23000000 = 19500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/am_tc_en_arlis229632.txt (sha256 ecf06b690138be36, offset 884702), in force: art. 233(7) phase-in: 75 % for 2025, 100 % for 2026 and later; Tax Code of RA (HO-165-N), official English ARLIS consolidated text (arlis 229632) as amended to HO-487-N of 17.12.2025; in force 2026: "2025 — in the amount of 75 percent and for the reporting year of 2026 and for further reporting years — in the amount of 100 percent". Reviewed. -/
theorem anchor_AmGlobal_phasePct_o8 : AmGlobal.phasePct 2026 = 100 ∧ AmGlobal.phasePct 2025 = 75 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/am_sd186_art8_gl_f8fe1fad.md (sha256 9b4f8c19669f5443, offset 326), in force: Law HO-186 on State Duty art. 8 (base duty 1 000 AMD) and art. 16(36)(2)(d) "այլ անշարժ գույքի | բազային տուրքի քսանապատիկի չափով" (20-fold, law/am_sd186_art16_gl_f8fe1fad.md): 20 x 1 000 = 20 000; lexifina/armenia-law @f8fe1fad consolidated to HO-386-N 03.07.2026; in force 2026: "Բազային տուրքի չափ է սահմանվում 1000 դրամը:". Reviewed. -/
theorem anchor_AmGlobal_regDuty_o8 : AmGlobal.regDuty = 20000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/am_tc_en_arlis229632.txt (sha256 ecf06b690138be36, offset 898024), in force: art. 244(1) passenger cars 121-250 hp; at 200 hp (hp100 = 20000, unit AMD x 100 per hp x 100): 300 x 20000 + 1000 x (20000 - 15000) = 6 000 000 + 5 000 000 = 11 000 000 (= AMD 300 x 200 + 1 000 x 50 = 110 000 AMD); Tax Code of RA (HO-165-N), official English ARLIS consolidated text (arlis 229632) as amended to HO-487-N of 17.12.2025; in force 2026: "b. 121-250 (inclusive) horsepower — AMD 300 per horsepower, as well as additional AMD 1 000 per each horsepower exceeding 150 horsepower;". Reviewed. -/
theorem anchor_AmGlobal_vptFull_o8 : AmGlobal.vptFull .car 5 20000 = 11000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/am_tc_en_arlis229632.txt (sha256 ecf06b690138be36, offset 899161), in force: art. 244(5) age reduction 10 % a year, at most 50 %; 2026 tax year: release 2024 -> 100, 2023 -> 90, 2010 -> 50 (cap); Tax Code of RA (HO-165-N), official English ARLIS consolidated text (arlis 229632) as amended to HO-487-N of 17.12.2025; in force 2026: "shall be reduced in the amount of 10 percent of the tax but not more than 50 percent of the property tax amount". Reviewed. -/
theorem anchor_AmGlobal_vptAgePct_o8 : AmGlobal.vptAgePct 2026 2024 = 100 ∧ AmGlobal.vptAgePct 2026 2023 = 90 ∧ AmGlobal.vptAgePct 2026 2010 = 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/am_tc_en_arlis229632.txt (sha256 ecf06b690138be36, offset 695865), in force: art. 168(1)(2) table row up to 50 hp: years 1-3 AMD 2,5, 4th 3 (x1,2), 8th+ 5 (x2): factor10 3rd year 10, 4th 12, 8th 20; base10 25 (2,5 AMD) up to 50 hp, 125 (12,5 AMD) 151-200 hp; Tax Code of RA (HO-165-N), official English ARLIS consolidated text (arlis 229632) as amended to HO-487-N of 17.12.2025; in force 2026: "up to 50 horsepower AMD 2.5 AMD 2.5 AMD 2.5 AMD 3 AMD 3.5 AMD 4 AMD 4.5 AMD 5". Reviewed. -/
theorem anchor_AmGlobal_envYearFactor10_o8 : AmGlobal.envYearFactor10 2026 2024 = 10 ∧ AmGlobal.envYearFactor10 2026 2023 = 12 ∧ AmGlobal.envYearFactor10 2026 2019 = 20 ∧ AmGlobal.envBase10 5000 = 25 ∧ AmGlobal.envBase10 20000 = 125 := by decide
