import ThGlobal.Corporate
import ThGlobal.EntityPitConcepts
import ThGlobal.Transfers

/-!
# ThGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/th_rc_rate_schedule_rd5938_text.md (sha256 4e409241f0e09680, offset 2066), in force: Revenue Code income tax rate schedule (2) (ข), (ค) for s. 70 (rd.go.th/5938.html, saved in th/law); in force 2025 and 2026 (statutory rates before treaties): "(ข) ภาษีตามมาตรา 70 นอกจากที่ระบุใน (ค) ร้อยละ 15 ( ดูพระราชกฤษฎีกา (ฉบับที่ 377) พ.ศ.2544 ) (ค) ภาษีตามมาตรา 70 เฉพาะกรณีการจ่ายเงินได้พึงประเมินตามมาตรา 40(4)(ข) ร้อยละ 10". Reviewed. -/
theorem anchor_ThGlobal_Corporate_wht_o8 : ThGlobal.Corporate.wht.rules.map (·.rateBp) = [1000, 1500, 1500, 1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/th_rc_s38-64_rd5937_text_20261127.md (sha256 3b6fd25a62dc5dcf, offset 31912), in force: Revenue Code s. 47 (1) (ก) 60 000 baht and s. 47 (6) cap 120 000 baht (Act No. 44 B.E. 2560; rd.go.th/5937.html updated 17 November 2026); in force 2025 and 2026: "(6) ในกรณีผู้มีเงินได้เป็นห้างหุ้นส่วนสามัญหรือคณะบุคคลที่มิใช่นิติบุคคล ให้หักลดหย่อนได้ตาม (1) (ก) สำหรับผู้เป็นหุ้นส่วนหรือบุคคลในคณะบุคคลแต่ละคนซึ่งเป็นผู้อยู่ในประเทศไทย แต่รวมกันต้องไม่เกิน 120,000 บาท". Reviewed. -/
theorem anchor_ThGlobal_EntityPitConcepts_allowance_o8 : ThGlobal.EntityPitConcepts.perPartnerAllowance = 60000 ∧ ThGlobal.EntityPitConcepts.partnerAllowanceCap = 120000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/th_rc_s38-64_rd5937_text_20261127.md (sha256 3b6fd25a62dc5dcf, offset 21580), in force: Revenue Code s. 42 (27), (28) (rd.go.th/5937.html, updated 17 November 2026, saved 2026-11-27); in force 2025 and 2026: 20 000 000 / 10 000 000 baht annual exempt parts: "เฉพาะเงินได้ในส่วนที่ไม่เกินยี่สิบล้านบาทตลอดปีภาษีนั้น (28) เงินได้ที่ได้รับจากการอุปการะโดยหน้าที่ธรรมจรรยาหรือจากการให้โดยเสน่หาเนื่องในพิธีหรือตามโอกาสแห่งขนบธรรมเนียมประเพณี ทั้งนี้ จากบุคคลซึ่งมิใช่บุพการี ผู้สืบสันดาน หรือคู่สมรสเฉพาะเงินได้ในส่วนที่ไม่เกินสิบล้านบาทตลอดปีภาษีนั้น". Reviewed. -/
theorem anchor_ThGlobal_Transfers_gift_allowance_o8 : ThGlobal.Transfers.gift.classes.map (·.allowance) = [20000000, 10000000] ∧ ThGlobal.Transfers.gift.classOf .child = 0 ∧ ThGlobal.Transfers.gift.classOf .spouse = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/th_inhtax2558_s012_gl_20261212.md (sha256 104133cf7ecd6174, offset 82), in force: Inheritance Tax Act B.E. 2558 (Office of the Council of State text, in force 1.2.2016, unamended; Global law thailand-law@8e19a76; law/th_inhtax2558_s012 / s016_gl_20261212.md + ARCHIVE_INDEX): s. 12 tax only on the part above 100 million baht from each estate: "ถ้ามรดกที่ได้รับมาจากเจ้ามรดกแต่ละรายรวมกันมีมูลค่าเกินหนึ่งร้อยล้านบาท ต้องเสียภาษีเฉพาะส่วนที่เกินหนึ่งร้อยล้านบาท". Reviewed. -/
theorem anchor_ThGlobal_Transfers_inh_allowance_a22 : ThGlobal.Transfers.inh.classes.map (·.allowance) = [100000000, 100000000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/th_inhtax2558_s016_gl_20261212.md (sha256 210c0d534f9007ee, offset 9), in force: Inheritance Tax Act B.E. 2558 (Office of the Council of State text, in force 1.2.2016, unamended; Global law thailand-law@8e19a76; law/th_inhtax2558_s012 / s016_gl_20261212.md + ARCHIVE_INDEX): s. 16 10 %, 5 % for ascendants and descendants (class 0 = child / grandchild / parent): "ให้ผู้มีหน้าที่เสียภาษีคำนวณและเสียภาษีในอัตราร้อยละสิบของมูลค่ามรดกในส่วนที่ต้องเสียภาษีตามมาตรา ๑๒ แต่ถ้าผู้ได้รับมรดกเป็นบุพการี หรือผู้สืบสันดานให้เสียภาษีในอัตราร้อยละห้า". Reviewed. -/
theorem anchor_ThGlobal_Transfers_inh_rates_a22 : ThGlobal.Transfers.inh.classes.map (·.sched) = [TaxKernel.Schedule.flat (5 * 100), TaxKernel.Schedule.flat (10 * 100)] ∧ ThGlobal.Transfers.inh.classOf .child = 0 ∧ ThGlobal.Transfers.inh.classOf .parent = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/th_rc_s38-64_rd5937_text_20261127.md (sha256 3b6fd25a62dc5dcf, offset 41561), in force: Revenue Code s. 48 (6), (7) (rd.go.th/5937.html, updated 17 November 2026); in force 2025 and 2026: 5 % separate rate: "(6) ผู้มีเงินได้จะเลือกเสียภาษีในอัตราร้อยละ 5 ของเงินได้ส่วนที่เกินยี่สิบล้านบาท โดยไม่ต้องนำไปรวมคำนวณภาษีตาม (1) และ (2) ก็ได้". Reviewed. -/
theorem anchor_ThGlobal_Transfers_gift_rate_o8 : ThGlobal.Transfers.gift.classes.map (·.sched) = [TaxKernel.Schedule.flat (5 * 100), TaxKernel.Schedule.flat (5 * 100)] := by decide
