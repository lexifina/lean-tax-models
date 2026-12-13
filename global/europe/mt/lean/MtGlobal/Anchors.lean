import MtGlobal.Consumption
import MtGlobal.Corporate
import MtGlobal.Other
import MtGlobal.Y2026.Req58Childcare14n
import MtGlobal.Y2026.Req76Rental20

/-!
# MtGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cap123.txt (sha256 4ab01721e228a68e, offset 245936), in force: Income Tax Act (Cap. 123) art. 14 (1) (n), legislation.mt consolidated PDF fetched 21.11.2026: "up to a maximum of nine hundred and thirty- five Euro (€935) per child;". Reviewed. -/
theorem anchor_MtGlobal_Y2026_Req58Childcare14n_capEur : MtGlobal.Y2026.Req58Childcare14n.capEur = 935 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cap123.txt (sha256 4ab01721e228a68e, offset 347678), in force: Income Tax Act (Cap. 123) art. 31D (2), legislation.mt consolidated PDF fetched 21.11.2026: "be at the rate of fifteen cents (0.15) on every euro of the XV. 2016.19.; gross rental income received.". Reviewed. -/
theorem anchor_MtGlobal_Y2026_Req76Rental20_art31DRatePct : MtGlobal.Y2026.Req76Rental20.art31DRatePct = 15 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cap406.txt (sha256 a0bb68fdfeb9405c, offset 47003), in force: Value Added Tax Act (Cap. 406) art. 19 (1), legislation.mt consolidated PDF (saved 21.11.2026): "19. (1) The tax chargeable on every taxable supply, other than Rate of tax. a supply referred to in sub-article (2), shall be at the rate of Substituted by: X. 2003.10. eighteen per cent of the taxable value of the supply.". Reviewed. -/
theorem anchor_MtGlobal_Consumption_vat : MtGlobal.Consumption.vat.standard = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita56_gl_20260310.txt (sha256 55a479281a0b1d58, offset 20110), in force: Income Tax Act (Cap. 123) art. 56 as amended to Act III of 2026, lexifina/malta-law@a448371 (official: legislation.mt/eli/act/2026/3): art. 56 (6): "(6) The tax shall be charged at the rate of thirty-five cents (0.35) on every euro of the chargeable income of every - (a) company;". Reviewed. -/
theorem anchor_MtGlobal_Corporate_cit : MtGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (35 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ita56_gl_20260310.txt (sha256 55a479281a0b1d58, offset 20110), in force: Income Tax Act (Cap. 123) art. 56(6), state in force from 2026-03-10 (malta-law@a4483712, legislation.mt): "(6) The tax shall be charged at the rate of thirty-five cents (0.35) on every euro of the chargeable income of every - (a) company;". Reviewed. -/
theorem anchor_A11_MtGlobal_Corporate_cit : MtGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (35 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vat19_gl_20210701.txt (sha256 0b27d238e688f841, offset 19), in force: VAT Act (Cap. 406) art. 19(1), current consolidated text (malta-law@68ab638e, base consolidation, legislation.mt https://legislation.mt/eli/cap/406/eng; no change recorded up to 6 Oct 2026): 'eighteen per cent'; reduced rates (Eighth Schedule) not checked: "(1) The tax chargeable on every taxable supply, other than a supply referred to in sub-article (2), shall be at the rate of eighteen per cent of the taxable value of the supply.". Reviewed. -/
theorem anchor_A11_MtGlobal_Consumption_vat_standard : MtGlobal.Consumption.vat.standard = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sl123_26_r3_gl.md (sha256 2bf4a94355442682, offset 488), in force: S.L. 123.26 reg. 3(d); Mirror text consolidated to 2026-10-06 (malta-law 1f6ce696), in force for 2026: "(d) a further amount equivalent to twenty per cent of the income remaining". Reviewed. -/
theorem anchor_MtRental_furtherDed : MtGlobal.Y2026.Req76Rental20.furtherDedRatePct = 20 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cap368_sch4_gl.md (sha256 aa33efad7b849c3f, offset 1088), in force: Cap. 368 Fourth Schedule item 1A (petrol and diesel PM <= 0.005 g/km); Mirror text consolidated to 2026-10-06 (malta-law 1f6ce696), in force for 2026: "Under Category 1A, CO2 emissions data are measured according to NEDC standard Petrol-engined Year 0 1 2 3 4 5 6 7 CO2 € € € € € € € € 0g/km up to and including 100 100 100 100 100 125 138 151 100g/km More than 100g/km up to 125 125 125 125 125 153 166 181 and including 130g/km More than 130g/km up to 140 140 140 140 140 170 185 202 and including 140g/km More than 140g/km up to 160 160 160 160 160 ". Reviewed. -/
theorem anchor_MtLc_1A : MtGlobal.Other.lcE1A = [100, 130, 140, 150, 180, 220, 250] ∧ MtGlobal.Other.lcFees = [[100, 100, 100, 100, 100, 125, 138, 151, 166, 183, 201, 221, 244, 268, 295], [125, 125, 125, 125, 125, 153, 166, 181, 198, 216, 236, 259, 283, 310, 339], [140, 140, 140, 140, 140, 170, 185, 202, 220, 240, 262, 286, 312, 342, 374], [160, 160, 160, 160, 160, 195, 213, 232, 253, 276, 302, 330, 361, 395, 433], [205, 205, 205, 205, 205, 250, 273, 297, 324, 354, 387, 424, 463, 507, 556], [275, 275, 275, 275, 275, 338, 369, 403, 441, 483, 528, 579, 634, 695, 762], [375, 375, 375, 375, 375, 463, 506, 554, 607, 666, 730, 800, 878, 963, 1057], [525, 525, 525, 525, 525, 650, 713, 781, 857, 940, 1032, 1125, 1125, 1125, 1125]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cap368_20261122.txt (sha256 be9868e73cbd9bac, offset 150109), in force: Cap. 368 Fourth Schedule item 1B (WLTP, from 1.1.2021: same fees as item 1A, bands 125/175/200/225/250/275/300 g/km); legislation.mt consolidated version of 22.11.2026: "1B. Annual circulation licence fees for new M1 (passenger vehicles) registered as per the Second Schedule Category AA on or after 1 st January, 2021. Under Category 1B, the CO 2 emissions data are measured according to WLTP standard: Petrol and Diesel Engines Year 0 1 2 3 4 5 6 7 0g/km - 125g/km 100 100 100 100 100 125 138 151 126g/km up to 175g/km 125 125 125 125 125 153 166 181 176g/km up to 200". Reviewed. -/
theorem anchor_MtLc_1B : MtGlobal.Other.lcE1B = [125, 175, 200, 225, 250, 275, 300] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cap368_sch4_gl.md (sha256 aa33efad7b849c3f, offset 8193), in force: Cap. 368 Fourth Schedule item 2 (before 2009: petrol and diesel tables by engine class); Mirror text consolidated to 2026-10-06 (malta-law 1f6ce696), in force for 2026: "2. Annual circulation licence fees for M1 motor vehicles, caravans and motor-homes registered in Malta or in any other Member State before 1st January, 2009, excluding those mentioned in item 6, and motor vehicles for hire and light passenger transport vehicles, registered in Malta or in any other Member State before 1st January, 2010.. Petrol-engined Year 0 1 2 3 4 5 6 7 Engine capacity € € € € €". Reviewed. -/
theorem anchor_MtLc_2 : MtGlobal.Other.lcE2 = [1300, 1449, 1500, 1800, 2000] ∧ MtGlobal.Other.lc2P = [[90, 90, 90, 90, 90, 90, 90, 101, 102, 103, 104, 106, 107, 108, 110, 111, 113, 114, 116, 117], [120, 120, 120, 120, 120, 120, 120, 134, 136, 137, 139, 141, 143, 145, 147, 148, 150, 152, 154, 156], [135, 135, 135, 135, 135, 135, 135, 151, 154, 158, 161, 165, 168, 172, 176, 180, 184, 188, 192, 196], [145, 145, 145, 145, 145, 145, 145, 162, 167, 172, 177, 182, 187, 193, 199, 205, 211, 218, 225, 232], [225, 225, 225, 225, 225, 225, 225, 253, 256, 260, 263, 267, 271, 274, 278, 282, 286, 290, 294, 298], [395, 395, 395, 395, 395, 395, 395, 447, 453, 460, 466, 473, 479, 486, 493, 500, 507, 515, 522, 529]] ∧ MtGlobal.Other.lc2D = [[98, 98, 98, 98, 98, 98, 98, 109, 110, 112, 113, 115, 116, 118, 119, 121, 123, 124, 126, 127], [130, 130, 130, 130, 130, 130, 130, 145, 147, 149, 151, 155, 155, 157, 159, 161, 163, 166, 168, 170], [147, 147, 147, 147, 147, 147, 147, 164, 168, 172, 175, 179, 183, 187, 191, 196, 200, 205, 209, 214], [157, 157, 157, 157, 157, 157, 157, 175, 181, 186, 192, 198, 204, 210, 216, 223, 230, 237, 245, 252], [245, 245, 245, 245, 245, 245, 245, 276, 280, 283, 287, 291, 295, 299, 303, 308, 312, 316, 320, 325], [432, 432, 432, 432, 432, 432, 432, 489, 496, 503, 510, 517, 525, 532, 540, 548, 556, 563, 572, 580]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cap382_sch_third_gl.md (sha256 e24086c4b1a4bfd1, offset 107), in force: Third Schedule; Cap. 382 (Excise Duty Act), malta-law mirror consolidated to 2026-10-06 (1f6ce696), in force for 2026. The literals are pinned by the #guard tests next to cigaretteDue and by anchor_MtExcise_rates (cigarette record): "Cigarettes 23.4% of the retail price plus €107 per 1000 cigarettes but not less than €165 per 1000 cigarettes". Reviewed. -/
theorem anchor_MtCig_due : MtGlobal.Consumption.cigaretteDue { good := .cigarettes, amount := 7350, quantity := 20000000 } = 3859 ∧ MtGlobal.Consumption.cigaretteDue { good := .cigarettes, amount := 100, quantity := 20000000 } = 3300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cap382_sch_fourth_gl.md (sha256 5f2a2859192c66f6, offset 256), in force: Fourth Schedule (petrol 359, gas oil 330 per 1000 l; heating gas oil 172.09 per 1000 l for listed users and against a request for refund, else 413.078) and Second Schedule (beer €4.60 per hl per % vol, wine €0.205 per litre, ethyl alcohol €0.136 per % vol per litre) and Third Schedule (cigarettes); Cap. 382 (Excise Duty Act), malta-law mirror consolidated to 2026-10-06 (1f6ce696), in force for 2026: "Unleaded petrol falling within CN Codes 2710.12.41, €359 per 1000 2710.12.45 and 2710.12.49 litres Gas Oil falling within CN Codes 2710.19.42 to 2710.19.48 or €330 per 1000 2710.20.11 to 2710.20.19 litres". Reviewed. -/
theorem anchor_MtExcise_rates : MtGlobal.Consumption.excise.rates.map (fun r => (r.perUnitNum, r.perUnitDen, r.adValoremBp, r.minNum, r.minDen)) = [(107, 1000, 2340, 33, 200), (23, 5, 0, 0, 1), (41, 200, 0, 0, 1), (68, 5, 0, 0, 1), (359, 1000, 0, 0, 1), (33, 100, 0, 0, 1), (17209, 100000, 0, 0, 1)] := by decide
