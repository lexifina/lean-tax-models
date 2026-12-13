import InGlobal.Consumption
import InGlobal.Corporate
import InGlobal.Cover
import InGlobal.CxeConcepts
import InGlobal.Y2026.Consumption

/-!
# InGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/in_egazette_266209_gsr641E_2025-09-17.txt (sha256 8c3067b510dcc1d5, offset 176265), in force: Notification No. 9/2025-Central Tax (Rate), G.S.R. 641(E), 17.9.2025 (e-gazette 266209, in force 22.9.2025; superseding 01/2017): central tax 2.5 / 9 / 20 % for Schedules I / II / III; with the equal state tax (SGST / UTGST) the GST slots are 5 / 18 / 40 % (the 28 % slot and the threshold are not anchored): "hereby notifies the rate of central tax of- (i) 2.5 per cent. in respect of goods specified in Schedule I; (ii) 9 per cent. in respect of goods specified in Schedule II; (iii) 20 per cent. in respect of goods specified in Schedule III;". Reviewed. -/
theorem anchor_InGlobal_Y2026_Consumption_gst3 : InGlobal.Y2026.Consumption.gst3.reduced = 2 * 25 * 10 ∧ InGlobal.Y2026.Consumption.gst3.standard = 2 * 9 * 100 ∧ InGlobal.Y2026.Consumption.gst3.reduced2 = 2 * 20 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt (sha256 276f7978f27e6a79, offset 635883), in force: Income-tax Act, 2025 (Act 30 of 2025, e-gazette 265620 of 21.8.2025), in force from 1.4.2026 (s. 1(3): "it shall come into force on the 1st April, 2026"); applies to tax year 2026-27: s. 200(1) (successor of 1961 Act s. 115BAA) 22 % on the option of a domestic company (model unit: basis points): "the income-tax payable for a tax year shall be at the rate of 22%, at the option of a person being a domestic company". Reviewed. -/
theorem anchor_InGlobal_Corporate_cit_o3 : InGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat 2200 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt (sha256 276f7978f27e6a79, offset 642742), in force: Income-tax Act, 2025 (Act 30 of 2025, e-gazette 265620 of 21.8.2025), in force from 1.4.2026 (s. 1(3): "it shall come into force on the 1st April, 2026"); applies to tax year 2026-27: s. 202(1) Table. exact values: 2 734 567 -> 400000*5%+400000*10%+400000*15%+400000*20%+400000*25% = 20000+40000+60000+80000+100000 = 300000, plus (2734567-2400000)*30% = 334567*0.30 = 100370.1 -> 100370 (floor), total 400370; 1 357 913 -> 20000+40000+(157913*15% = 23686.95 -> 23686) = 83686; 400 000 -> Nil: "1. Upto ₹400000 Nil 2. From ₹400001 to ₹800000 5% 3. From ₹800001 to ₹1200000 10% 4. From ₹1200001 to ₹1600000 15% 5. From ₹1600001 to ₹2000000 20% 6. From ₹2000001 to ₹2400000 25% 7. Above ₹2400000 30%". Reviewed. -/
theorem anchor_InGlobal_Cover_slab_o3 : InGlobal.Cover.slab 2734567 = 400370 ∧ InGlobal.Cover.slab 1357913 = 83686 ∧ InGlobal.Cover.slab 400000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/in_egazette_271439_finance_act_2026_2026-03-30.txt (sha256 93ff0ed2a206f71e, offset 26428), in force: Finance Act, 2026 (e-gazette 271439 of 30.3.2026) s. 3 and First Schedule, for the tax year commencing 1.4.2026 under Act 30 of 2025: First Schedule Part I-B Paragraph F Table Sl. 10 (s. 202; individual, HUF, AOP, BOI): (i) above 50 lakh to 1 crore 10 %, (ii) above 1 crore to 2 crore 15 %, (iii) above 2 crore 25 % (excluding dividend / s. 196-198 gains; their surcharge is capped at 15 %, clause (v): not modelled here). exact values on tax 100 000: 6 000 000 -> 10 % = 10000; 15 000 000 -> 15 % = 15000; 25 000 000 -> 25 % = 25000; 5 000 000 (not exceeding) -> 0: "exceeds ₹ 10000000 but does not exceed ₹ 20000000, at the (v) every artificial rate of 15%; juridical person referred to in section 2(77)(g) of (iii) where the total income the said Act. (excluding dividend income or capital gains under the provisions of sections 196, 197 and 198 of the said Act) exceeds ₹ 20000000, at the rate of 25%;". Reviewed. -/
theorem anchor_InGlobal_Cover_surchargeHuf_o3 : InGlobal.Cover.surchargeHuf 6000000 100000 = 10000 ∧ InGlobal.Cover.surchargeHuf 15000000 100000 = 15000 ∧ InGlobal.Cover.surchargeHuf 25000000 100000 = 25000 ∧ InGlobal.Cover.surchargeHuf 5000000 100000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt (sha256 276f7978f27e6a79, offset 727614), in force: Income-tax Act, 2025 (Act 30 of 2025, e-gazette 265620 of 21.8.2025), in force from 1.4.2026 (s. 1(3)); applies to tax year 2026-27: s. 227(3) Table, daily tonnage income per qualifying ship (model unit: 1/100 rupee per 100 tons a day; tonDeemed = bands x 365 / 10000). exact values: 30 000 t -> (1000*7000 + 9000*5300 + 15000*4200 + 5000*2900)*365/10000 = 132 200 000*365/10000 = 4 825 300 = (11770 + 29*50)*365; 17 000 t -> (7 000 000 + 47 700 000 + 7000*4200)*365/10000 = 3 069 650 = (5470 + 42*70)*365; 5 000 t -> (7 000 000 + 4000*5300)*365/10000 = 1 029 300 = (700 + 53*40)*365: "1. Up to 1000. ₹ 70 for each 100 tons. 2. Exceeding 1000 but not more than ₹ 700 plus ₹ 53 for each 10000. 100 tons exceeding 1000 tons. 3. Exceeding 10000 but not more than ₹ 5470 plus ₹ 42 for each 25000. 100 tons exceeding 10000 tons. 4. Exceeding 25000. ₹ 11770 plus ₹ 29 for each 100 tons exceeding 25000 tons.". Reviewed. -/
theorem anchor_InGlobal_CxeConcepts_params26_o3 : InGlobal.CxeConcepts.params26.ton.map (fun t => InGlobal.CxeConcepts.tonDeemed t 30000) = some 4825300 ∧ InGlobal.CxeConcepts.params26.ton.map (fun t => InGlobal.CxeConcepts.tonDeemed t 17000) = some 3069650 ∧ InGlobal.CxeConcepts.params26.ton.map (fun t => InGlobal.CxeConcepts.tonDeemed t 5000) = some 1029300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/in_egazette_266209_gsr641E_2025-09-17.txt (sha256 8c3067b510dcc1d5, offset 176309), in force: Notification No. 09/2025-Central Tax (Rate), G.S.R. 641(E) of 17.9.2025 (from 22.9.2025): central tax 2.5 / 9 / 20 per cent; the model rates are CGST + the equal SGST / UTGST half (= IGST), i.e. twice the central rate: "(i) 2.5 per cent. in respect of goods specified in Schedule I; (ii) 9 per cent. in respect of goods specified in Schedule II; (iii) 20 per cent. in respect of goods specified in Schedule III;". Reviewed. -/
theorem anchor_InGlobal_Consumption_gst2 : InGlobal.Consumption.gst2.standard = 2 * 9 * 100 ∧ InGlobal.Consumption.gst2.reduced = 2 * 25 * 10 ∧ InGlobal.Consumption.gst2.reduced2 = 2 * 20 * 100 := by decide
